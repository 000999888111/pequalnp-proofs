import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1956_aux

inductive Tree (A O : Type) where
  | ref : A → Tree A O
  | gate : O → Tree A O → Tree A O → Tree A O
  deriving DecidableEq

namespace Tree
variable {A O : Type}
def gates : Tree A O → ℕ
  | .ref _ => 0
  | .gate _ l r => l.gates + r.gates + 1

def refs : Tree A O → List A
  | .ref a => [a]
  | .gate _ l r => l.refs ++ r.refs

def shape : Tree A O → List (Option O)
  | .ref _ => [none]
  | .gate op l r => some op :: (l.shape ++ r.shape)

@[simp] theorem refs_length (t : Tree A O) : t.refs.length = t.gates + 1 := by
  induction t with
  | ref => rfl
  | gate op a b ha hb => simp [refs, gates, ha, hb]; omega

@[simp] theorem shape_length (t : Tree A O) : t.shape.length = 2*t.gates+1 := by
  induction t with
  | ref => rfl
  | gate op a b ha hb => simp [shape,gates,ha,hb]; omega

def parse : ℕ → List (Option O) → List A → Option (Tree A O × List (Option O) × List A)
  | 0, _, _ => none
  | _+1, none :: s, a :: r => some (.ref a, s, r)
  | n+1, some op :: s, r => do
    let (l,s,r) ← parse n s r
    let (h,s,r) ← parse n s r
    pure (.gate op l h, s, r)
  | _+1, _, _ => none

theorem parse_shape (t : Tree A O) (n : ℕ) (hn : t.gates < n)
    (s : List (Option O)) (r : List A) :
    parse n (t.shape ++ s) (t.refs ++ r) = some (t,s,r) := by
  induction t generalizing n s r with
  | ref a =>
    cases n with
    | zero => omega
    | succ n => rfl
  | gate op l h hl hh =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [gates] at hn
      simp [shape,refs,List.append_assoc,parse,hl n (by omega),hh n (by omega)]

end Tree

abbrev Forest (A O : Type) := Tree A O × Tree A O
def size {A O : Type} (p : Forest A O) := p.1.gates+p.2.gates

abbrev Code (A O : Type) (b : ℕ) := (Fin (2*b+2) → Option O) × (Fin (b+2) → A)

def encode {A O : Type} [Inhabited A] (b : ℕ) (p : Forest A O) : Code A O b :=
  (fun i => (p.1.shape++p.2.shape).getD i.val none,
   fun i => (p.1.refs++p.2.refs).getD i.val default)

theorem ofFn_getD_pad {A : Type} (l : List A) (d : A) (n : ℕ) (h : l.length ≤ n) :
    List.ofFn (fun i : Fin n => l.getD i.val d) = l ++ List.replicate (n-l.length) d := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    by_cases hl : i < l.length
    · simp [List.getElem_ofFn, hl,List.getD_eq_getElem?_getD]
    · simp [List.getElem_ofFn, List.getElem_append, hl,List.getD_eq_getElem?_getD]

def decode {A O : Type} (b : ℕ) (code : Code A O b) : Option (Forest A O) := do
  let (l,s,r) ← Tree.parse (b+1) (List.ofFn code.1) (List.ofFn code.2)
  let (h,_,_) ← Tree.parse (b+1) s r
  pure (l,h)

theorem decode_encode {A O : Type} [Inhabited A] (b : ℕ) (p : Forest A O) (hp : size p ≤ b) :
    decode b (encode b p) = some p := by
  rcases p with ⟨l,h⟩
  change l.gates + h.gates ≤ b at hp
  simp only [decode,encode]
  rw [ofFn_getD_pad _ _ _ (by simp; omega), ofFn_getD_pad _ _ _ (by simp; omega)]
  simp [List.append_assoc,Tree.parse_shape l (b+1) (by omega),Tree.parse_shape h (b+1) (by omega)]

theorem card_bounded_forests {A O : Type} [Fintype A] [Fintype O] [Inhabited A] (b : ℕ) :
    Nat.card {p : Forest A O // size p ≤ b} ≤
      (Fintype.card O + 1)^(2*b+2) * (Fintype.card A)^(b+2) := by
  let f (p : {p : Forest A O // size p ≤ b}) := encode b p.val
  have inj : Function.Injective f := by
    intro x y e
    have ee := congrArg (decode b) e
    change decode b (encode b x.val) = decode b (encode b y.val) at ee
    rw [decode_encode _ _ x.property,decode_encode _ _ y.property] at ee
    exact Subtype.ext (Option.some.inj ee)
  simpa [Code, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f inj
end PEqualNP.Outside.L_lib_1956_aux

namespace PEqualNP.Outside.L_lib_1956_aux
namespace Tree
variable {A O : Type} [DecidableEq A] [DecidableEq O]

def nodes : Tree A O → Finset (Tree A O)
  | .ref _ => ∅
  | .gate op l r => insert (.gate op l r) (l.nodes ∪ r.nodes)

def expand {b : ℕ} : Tree (A ⊕ Fin b) O → List (Tree A O) → Option (Tree A O × List (Tree A O))
  | .ref (.inl a), h => some (.ref a,h)
  | .ref (.inr j), h => do
      let t ← h[j.val]?
      pure (t,h)
  | .gate op l r, h => do
      let (x,h) ← expand l h
      let (y,h) ← expand r h
      let t := gate op x y
      pure (t,t::h)

private theorem pack_aux (t : Tree A O) (S : Finset (Tree A O)) (b : ℕ) (hs : S.card ≤ b)
    (ht : t.nodes ⊆ S) (h : List (Tree A O)) (hd : h.Nodup) (hin : ∀ x ∈ h, x ∈ S) :
    ∃ (p : Tree (A ⊕ Fin b) O) (g : List (Tree A O)),
      expand p h = some (t,g) ∧ g.Nodup ∧ (∀ x ∈ g, x ∈ S) ∧
      g.length = h.length + p.gates ∧ (∀ x ∈ g, x ∈ h ∨ x.gates ≤ t.gates) := by
  induction t generalizing h with
  | ref a =>
    exact ⟨.ref (.inl a),h,rfl,hd,hin,by simp [gates], fun x hx => Or.inl hx⟩
  | gate op l r il ir =>
    let t := gate op l r
    have hm : t ∈ S := ht (by simp [t,nodes])
    by_cases seen : t ∈ h
    · have idx := List.idxOf_lt_length_iff.mpr seen
      have hlen : h.length ≤ b := calc
        h.length = h.toFinset.card := (List.toFinset_card_of_nodup hd).symm
        _ ≤ S.card := Finset.card_le_card (fun x hx => hin x (List.mem_toFinset.mp hx))
        _ ≤ b := hs
      let j : Fin b := ⟨h.idxOf t,by omega⟩
      refine ⟨.ref (.inr j),h,?_,hd,hin,by simp [gates],fun x hx => Or.inl hx⟩
      have hj : h[j.val]? = some t := by
        change h[h.idxOf t]? = some t
        rw [List.getElem?_eq_getElem idx]
        exact congrArg some (List.getElem_idxOf idx)
      simp [expand,hj,t]
    · have left : l.nodes ⊆ S := fun _ hx => ht (by simp [nodes,hx])
      have right : r.nodes ⊆ S := fun _ hx => ht (by simp [nodes,hx])
      obtain ⟨pl,hl,el,dl,sl,nl,smallL⟩ := il left h hd hin
      obtain ⟨pr,hr,er,dr,sr,nr,smallR⟩ := ir right hl dl sl
      have ltL : l.gates < t.gates := by simp [t,gates]
      have ltR : r.gates < t.gates := by simp [t,gates]
      have fresh : t ∉ hr := by
        intro hx
        rcases smallR t hx with hy|hy
        · rcases smallL t hy with hz|hz
          · exact seen hz
          · omega
        · omega
      refine ⟨.gate op pl pr,t::hr,?_,List.nodup_cons.mpr ⟨fresh,dr⟩,?_,?_,?_⟩
      · simp [expand,el,er,t]
      · simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hm (sr)
      · simp [gates,nl,nr]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact Or.inr le_rfl
        · rcases smallR x hx with hy|hy
          · exact (smallL x hy).imp_right (fun hz => hz.trans ltL.le)
          · exact Or.inr (hy.trans ltR.le)

theorem pack_forest (p : Forest A O) (b : ℕ) (hp : (p.1.nodes ∪ p.2.nodes).card ≤ b) :
    ∃ q : Forest (A ⊕ Fin b) O, size q ≤ b ∧
      (do let (l,h) ← expand q.1 []
          let (r,_) ← expand q.2 h
          pure (l,r)) = some p := by
  let S := p.1.nodes ∪ p.2.nodes
  obtain ⟨l,h,el,dh,sh,nh,_⟩ := pack_aux p.1 S b hp Finset.subset_union_left [] (by simp) (by simp)
  obtain ⟨r,g,er,dg,sg,ng,_⟩ := pack_aux p.2 S b hp Finset.subset_union_right h dh sh
  refine ⟨(l,r),?_,by simp [el,er]⟩
  have bound : g.toFinset.card ≤ S.card := Finset.card_le_card (fun x hx => sg x (List.mem_toFinset.mp hx))
  rw [List.toFinset_card_of_nodup dg] at bound
  simp only [List.length_nil,zero_add] at nh
  change l.gates+r.gates ≤ b
  change S.card ≤ b at hp
  omega
end Tree
end PEqualNP.Outside.L_lib_1956_aux

namespace PEqualNP.Outside.L_lib_1956_aux
open PEqualNP.CircuitLowerBounds
abbrev Op := Bool → Bool → Bool
abbrev Expr (A : Type) := Tree A Op

def eval {A : Type} (env : A → Bool) : Expr A → Bool
  | .ref a => env a
  | .gate o x y => o (eval env x) (eval env y)

def next {A : Type} (d : A) (ws : List (Expr A)) (g : Gate) : Expr A :=
  match g.inputs with
  | [] => .gate (fun _ _ => g.op.eval []) (.ref d) (.ref d)
  | [i] => .gate (fun x _ => g.op.eval [x]) (ws.getD i (.ref d)) (.ref d)
  | i::j::_ => .gate (fun x y => g.op.eval [x,y]) (ws.getD i (.ref d)) (ws.getD j (.ref d))

theorem eval_read {A : Type} (env : A → Bool) (d : A) (hd : env d = false) (ws : List (Expr A)) (i : ℕ) :
    eval env (ws.getD i (.ref d)) = (ws.map (eval env)).getD i false := by
  have h : eval env (.ref d) = false := hd
  rw [← h, List.getD_map]

theorem eval_next {A : Type} (env : A → Bool) (d : A) (hd : env d=false) (ws : List (Expr A)) (g : Gate)
    (hg : g.inputs.length ≤ 2) :
    eval env (next d ws g) = g.op.eval (g.inputs.map (fun i => (ws.map (eval env)).getD i false)) := by
  obtain ⟨op,ins⟩ := g
  cases ins with
  | nil => rfl
  | cons i tail =>
    cases tail with
    | nil => simp only [next,eval,List.map_cons,List.map_nil,eval_read env d hd]
    | cons j rest =>
      cases rest with
      | nil => simp only [next,eval,List.map_cons,List.map_nil,eval_read env d hd]
      | cons k rest => simp at hg

def bankNodes {A : Type} [DecidableEq A] (ws : List (Expr A)) : Finset (Expr A) :=
  ws.toFinset.biUnion Tree.nodes

theorem read_nodes {A : Type} [DecidableEq A] (d : A) (ws : List (Expr A)) (i : ℕ) :
    (ws.getD i (.ref d)).nodes ⊆ bankNodes ws := by
  by_cases hi : i < ws.length
  · rw [List.getD_eq_getElem _ _ hi]
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.getElem_mem hi),hx⟩
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Tree.nodes]

theorem next_nodes {A : Type} [DecidableEq A] (d : A) (ws : List (Expr A)) (g : Gate) :
    (next d ws g).nodes ⊆ insert (next d ws g) (bankNodes ws) := by
  have merge (op : Op) (x y : Expr A) (hx : x.nodes ⊆ bankNodes ws) (hy : y.nodes ⊆ bankNodes ws) :
      (.gate op x y : Expr A).nodes ⊆ insert (.gate op x y) (bankNodes ws) :=
    Finset.insert_subset_insert _ (Finset.union_subset hx hy)
  obtain ⟨op,ins⟩ := g
  cases ins with
  | nil => exact merge _ _ _ (by simp [Tree.nodes]) (by simp [Tree.nodes])
  | cons i tail =>
    cases tail with
    | nil => exact merge _ _ _ (read_nodes d ws i) (by simp [Tree.nodes])
    | cons j rest => exact merge _ _ _ (read_nodes d ws i) (read_nodes d ws j)

def emit {A : Type} (d : A) (ws : List (Expr A)) (g : Gate) := ws ++ [next d ws g]

theorem emit_card {A : Type} [DecidableEq A] (d : A) (ws : List (Expr A)) (g : Gate) :
    (bankNodes (emit d ws g)).card ≤ (bankNodes ws).card+1 := by
  refine (Finset.card_le_card (t := insert (next d ws g) (bankNodes ws)) ?_).trans
    (Finset.card_insert_le _ _)
  intro x hx
  obtain ⟨y,hy,hx⟩ := Finset.mem_biUnion.mp hx
  simp [emit] at hy
  rcases hy with rfl|hy
  · exact next_nodes d ws g hx
  · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨y,List.mem_toFinset.mpr hy,hx⟩)

theorem fold_card {A : Type} [DecidableEq A] (d : A) (ws : List (Expr A)) (gs : List Gate) :
    (bankNodes (gs.foldl (emit d) ws)).card ≤ (bankNodes ws).card + gs.length := by
  induction gs generalizing ws with
  | nil => simp
  | cons g gs ih =>
    have a := ih (emit d ws g)
    have b := emit_card d ws g
    simp only [List.foldl_cons,List.length_cons]
    omega

theorem fold_eval {A : Type} (env : A → Bool) (d : A) (hd : env d=false)
    (ws : List (Expr A)) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    (gs.foldl (emit d) ws).map (eval env) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (ws.map (eval env)) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun x hx => hg x (List.mem_cons_of_mem _ hx))]
    simp [emit,eval_next env d hd ws g (hg g (by simp))]

end PEqualNP.Outside.L_lib_1956_aux

namespace PEqualNP.Outside.L_lib_1956_aux
open PEqualNP.CircuitLowerBounds
variable {X : Type} {n : ℕ}

def start (n : ℕ) : List (Expr (Fin n)) := List.ofFn fun i : Fin n => Tree.ref i

theorem start_empty (n : ℕ) : bankNodes (start n) = ∅ := by
  ext e
  simp [bankNodes,start,Tree.nodes]

def pairOut (env : X → Fin n → Bool) (p : Forest (Fin n) Op) : (X → Bool) × (X → Bool) :=
  (fun x => eval (env x) p.1, fun x => eval (env x) p.2)

def decodePair (env : X → Fin n → Bool) {b : ℕ} (p : Forest (Fin n ⊕ Fin b) Op) :
    Option ((X → Bool) × (X → Bool)) := do
  let (t,h) ← Tree.expand p.1 []
  let (u,_) ← Tree.expand p.2 h
  pure (pairOut env (t,u))

theorem physical_pack (env : X → Fin n → Bool) (d : Fin n) (hd : ∀ x, env x d=false)
    (C : Circuit) (hc : PEqualNP.MetaComplexity.FanInTwo C) (b : ℕ) (hb : C.size ≤ b) (i j : ℕ) :
    ∃ p : Forest (Fin n ⊕ Fin b) Op, size p ≤ b ∧ decodePair env p = some
      ((fun x => (C.wires (List.ofFn (env x))).getD i false),
       (fun x => (C.wires (List.ofFn (env x))).getD j false)) := by
  let ws := C.gates.foldl (emit d) (start n)
  let p : Forest (Fin n) Op := (ws.getD i (.ref d),ws.getD j (.ref d))
  have bound : (bankNodes ws).card ≤ b := by
    have h := fold_card d (start n) C.gates
    rw [start_empty,Finset.card_empty,zero_add] at h
    exact h.trans hb
  have sub : (p.1.nodes ∪ p.2.nodes) ⊆ bankNodes ws :=
    Finset.union_subset (read_nodes d ws i) (read_nodes d ws j)
  obtain ⟨q,hq,he⟩ := Tree.pack_forest p b ((Finset.card_le_card sub).trans bound)
  have eqWire (v : ℕ) (x : X) : eval (env x) (ws.getD v (.ref d)) =
      (C.wires (List.ofFn (env x))).getD v false := by
    rw [eval_read (env x) d (hd x)]
    have h := fold_eval (env x) d (hd x) (start n) C.gates (fun g hg => (hc g hg).2)
    change (ws.map _).getD v false = _
    rw [show ws.map (eval (env x)) = C.wires (List.ofFn (env x)) by
      simpa [ws,start,Circuit.wires,List.map_ofFn,Function.comp_def,eval] using h]
  have he' : decodePair env q = some (pairOut env p) := by
    unfold decodePair
    have h := congrArg (Option.map (pairOut env)) he
    cases el : Tree.expand q.1 [] with
    | none => simp [el] at h
    | some pair =>
      obtain ⟨l,hp⟩ := pair
      cases er : Tree.expand q.2 hp with
      | none => simp [el,er] at h
      | some pp => obtain ⟨r,hr⟩ := pp; simpa [el,er] using h
  refine ⟨q,hq,he'.trans ?_⟩
  congr 1
  exact Prod.ext (funext (eqWire i)) (funext (eqWire j))

theorem count_pairs [Fintype X] (env : X → Fin n → Bool) (d : Fin n) (hd : ∀ x, env x d=false)
    (b : ℕ) (E : Finset ((X → Bool) × (X → Bool)))
    (covers : ∀ e ∈ E, ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ b ∧
      ∃ i j : ℕ, (fun x => (C.wires (List.ofFn (env x))).getD i false) = e.1 ∧
        (fun x => (C.wires (List.ofFn (env x))).getD j false) = e.2) :
    E.card ≤ 17^(2*b+2)*(n+b)^(b+2) := by
  classical
  let : Inhabited (Fin n ⊕ Fin b) := ⟨.inl d⟩
  have pick (e : ↥E) : ∃ p : {p : Forest (Fin n ⊕ Fin b) Op // size p ≤ b},
      decodePair env p.val = some e.val := by
    obtain ⟨C,hc,hb,i,j,hi,hj⟩ := covers e.val e.property
    obtain ⟨p,hp,he⟩ := physical_pack env d hd C hc b hb i j
    exact ⟨⟨p,hp⟩,by rw [hi,hj] at he; exact he⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro x y h
    have := (hf x).symm.trans ((congrArg (fun p => decodePair env (Subtype.val p)) h).trans (hf y))
    exact Subtype.ext (Option.some.inj this)
  have fixed := card_bounded_forests (A := Fin n ⊕ Fin b) (O := Op) b
  let : Finite {p : Forest (Fin n ⊕ Fin b) Op // size p ≤ b} :=
    Finite.of_injective (fun p => encode b p.val) (by
      intro x y e
      exact Subtype.ext (Option.some.inj ((decode_encode b x.val x.property).symm.trans
        ((congrArg (decode b) e).trans (decode_encode b y.val y.property)))))
  have h := (Nat.card_le_card_of_injective f inj).trans fixed
  simpa [Nat.card_eq_fintype_card,Op] using h

end PEqualNP.Outside.L_lib_1956_aux

namespace PEqualNP.Outside.L_lib_1956_aux

theorem power_count (n b t : ℕ) (h : n+b ≤ 2^t) :
    17^(2*b+2)*(n+b)^(b+2) ≤ 2^(10*(b+1)+t*(b+2)) := by
  calc
    _ ≤ (2^5)^(2*b+2) * (2^t)^(b+2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left h _)
    _ = _ := by simp only [←pow_mul,←pow_add]; congr 1; omega

end PEqualNP.Outside.L_lib_1956_aux

namespace PEqualNP.Outside.L_lib_1956_aux
open Finset
abbrev Table (k : ℕ) := Fin k → Bool
def Agree {k : ℕ} (m : ℕ) (f g : Table k) := ∀ a : Fin k, m ≤ a.val → f a = g a

theorem agree_card {k m : ℕ} (hm : m ≤ k) (f : Table k) [DecidablePred (Agree m f)] :
    (univ.filter (Agree m f)).card = 2^m := by
  classical
  let write (p : Table m) (a : Fin k) := if h : a.val < m then p ⟨a.val,h⟩ else f a
  have inj : Function.Injective write := by
    intro p q e
    funext a
    have := congrFun e (⟨a.val,lt_of_lt_of_le a.isLt hm⟩ : Fin k)
    simpa [write,a.isLt] using this
  have equal : (univ.filter (Agree m f)) = univ.image write := by
    ext g
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      refine ⟨fun i => g ⟨i.val,lt_of_lt_of_le i.isLt hm⟩,?_⟩
      funext a
      dsimp [write]
      split_ifs with ha
      · rfl
      · exact h a (by omega)
    · rintro ⟨p,rfl⟩
      intro a ha
      simp [write,show ¬ a.val < m by omega]
  rw [equal,card_image_of_injective _ inj]
  simp [Table]

private theorem rel_card {A : Type} [Fintype A] [DecidableEq A] (s t : Finset A) (R : A → A → Prop)
    [DecidableRel R] : ((s ×ˢ t).filter (fun p => R p.1 p.2)).card =
      ∑ x ∈ s, (t.filter (R x)).card := by
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]

private theorem rel_swap {A : Type} [Fintype A] [DecidableEq A] (s t : Finset A) (R : A → A → Prop)
    [DecidableRel R] [DecidableRel (fun a b => R b a)] :
    ((s ×ˢ t).filter (fun p => R p.1 p.2)).card =
      ((t ×ˢ s).filter (fun p => R p.2 p.1)).card := by
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]
  exact Finset.sum_comm

theorem hard_fibers {k m : ℕ} (hm : m ≤ k) (hk : 2 ≤ k) (hm2 : 2 ≤ m)
    (easy : Finset (Table k)) (heasy : easy.card ≤ 2^(k-2))
    (D : Finset (Table k × Table k))
    (memD : ∀ f g, Agree m f g → f ≠ g → f ∉ easy → g ∉ easy → (f,g) ∈ D) :
    letI := Classical.propDecidable
    (∃ h : Table k, (univ.filter (fun f => Agree m f h ∧ f ∉ easy)).card ≥ 2^(m-1)) ∧
    2^(k+m-2) ≤ D.card := by
  classical
  let all : Finset (Table k) := univ
  let hard := all \ easy
  have alln : all.card = 2^k := by simp [all,Table]
  have eqsum : hard.card + easy.card = 2^k := by
    rw [←alln]
    exact card_sdiff_add_card_eq_card (by simp [all])
  have hkpow : 2^k = 4*2^(k-2) := by
    conv_lhs => rw [show k = k-2+2 by omega, pow_add]
    omega
  have hmpow : 2^m = 2*2^(m-1) := by
    conv_lhs => rw [show m = m-1+1 by omega,pow_succ]
    omega
  let R := Agree (k:=k) m
  have symmetric (x y : Table k) : R x y ↔ R y x := by
    constructor <;> intro h i hi <;> exact (h i hi).symm
  have tally (s : Finset (Table k)) :
      ((s ×ˢ all).filter (fun p => R p.1 p.2)).card = s.card*2^m := by
    rw [rel_card s all R]
    simp [R,all,agree_card hm]
  have reverse (s : Finset (Table k)) :
      ((all ×ˢ s).filter (fun p => R p.1 p.2)).card = s.card*2^m := by
    rw [rel_swap all s R]
    convert tally s using 2
    ext p
    simp only [mem_filter]
    rw [symmetric p.2 p.1]
  constructor
  · by_contra! h
    have full := reverse hard
    rw [rel_card all hard R] at full
    have strict : ∀ x ∈ all, (hard.filter (R x)).card < 2^(m-1) := by
      intro x _
      convert h x using 2
      ext y
      simp [hard,all,R,symmetric x y,and_comm]
    have les : ∑ x ∈ all, (hard.filter (R x)).card < all.card*2^(m-1) := by
      simpa using (sum_lt_sum_of_nonempty (s := all) (by simp [all]) strict)
    rw [full,alln] at les
    have lower : 2^k ≤ hard.card*2 := by omega
    rw [hmpow,←Nat.mul_assoc] at les
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right _ lower)) les
  · let total := (all ×ˢ all).filter (fun p => R p.1 p.2)
    let left := (easy ×ˢ all).filter (fun p => R p.1 p.2)
    let right := (all ×ˢ easy).filter (fun p => R p.1 p.2)
    let diag := all.image (fun x => (x,x))
    have cover : total ⊆ D ∪ left ∪ right ∪ diag := by
      intro v hv
      obtain ⟨f,g⟩ := v
      have hag := (mem_filter.mp hv).2
      by_cases h1 : f∈easy
      · simp [left,right,diag,all,h1,hag]
      by_cases h2 : g∈easy
      · simp [left,right,diag,all,h2,hag]
      by_cases e : f=g
      · subst g; simp [diag,all]
      · simp [memD f g hag e h1 h2]
    have nTotal := tally all
    have nLeft := tally easy
    have nRight := reverse easy
    have nDiag := Finset.card_image_le (s:=all) (f:=fun x => (x,x))
    have sizeCover := (card_le_card cover).trans (card_union_le ..)
    have sizeLeft := card_union_le D left
    have sizeRight := card_union_le (D∪left) right
    change total.card = _ at nTotal
    change left.card = _ at nLeft
    change right.card = _ at nRight
    change diag.card ≤ _ at nDiag
    rw [alln] at nDiag nTotal
    have e1 : 2^(k+m-2) = 2^(k-2)*2^m := by rw [←pow_add]; congr 1; omega
    have e2 : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm2
    rw [e1]
    nlinarith [Nat.mul_le_mul_right (2^m) heasy, Nat.mul_le_mul_left (2^(k-2)) e2]
end PEqualNP.Outside.L_lib_1956_aux

namespace PEqualNP.Outside.L_lib_1956_aux.Builders
section WireFacts
open scoped Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
variable {n m : ℕ}
abbrev Col (m : ℕ) := Fin m → Bool
noncomputable def raw (x : Fin m → Finset (Fin n)) (i : Fin m) :=
  List.ofFn (fun a : Fin n => decide (a ∈ x i)) ++ [false,true]
noncomputable def val (x : Fin m → Finset (Fin n)) (gs : List Gate) (p : ℕ) : Col m :=
  fun i => ((Circuit.mk gs 0).wires (raw x i)).getD p false
noncomputable def ix (gs : List Gate) := (List.range gs.length).filter fun j =>
  decide ((gs.getD j ⟨.or,[]⟩).op = GateOp.not)
noncomputable def trace (x : Fin m → Finset (Fin n)) (gs : List Gate) :=
  (ix gs).map fun j => val x gs (n+2+j)
noncomputable def sing (x : Fin m → Finset (Fin n)) (a : Fin n) : Col m := fun i => decide (a∈x i)
noncomputable def base (x : Fin m → Finset (Fin n)) : Set (Col m) :=
  {f | f=(fun _ => false) ∨ f=(fun _ => true) ∨ ∃ a, f=sing x a}
noncomputable def inv (f : Col m) : Col m := fun i => !(f i)
noncomputable def conj (f g : Col m) : Col m := fun i => f i && g i
noncomputable def disj (f g : Col m) : Col m := fun i => f i || g i

theorem wirelen (gs : List Gate) (u : List Bool) : ((Circuit.mk gs 0).wires u).length=u.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih => simpa [Circuit.wires,List.foldl_append,Nat.add_assoc] using congrArg Nat.succ ih

theorem old (x : Fin m → Finset (Fin n)) (gs : List Gate) (g : Gate) {p} (hp : p<n+2+gs.length) :
    val x (gs++[g]) p=val x gs p := by
  funext i
  have len := wirelen gs (raw x i)
  rw [show (raw x i).length=n+2 by simp [raw]] at len
  simp only [val,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change (((Circuit.mk gs 0).wires (raw x i)) ++ [_]).getD p false = _
  exact List.getD_append _ _ _ _ (by omega)

theorem fresh (x : Fin m → Finset (Fin n)) (gs : List Gate) (g : Gate) (i : Fin m) :
    val x (gs++[g]) (n+2+gs.length) i=g.op.eval (g.inputs.map fun p => val x gs p i) := by
  have len := wirelen gs (raw x i)
  rw [show (raw x i).length=n+2 by simp [raw]] at len
  simp only [val,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change ( ((Circuit.mk gs 0).wires (raw x i)) ++ [_]).getD _ false = _
  rw [←len,List.getD_append_right _ _ _ _ (by omega)]
  simp

theorem ixAdd (gs : List Gate) (g : Gate) :
    ix (gs++[g])=ix gs ++ (if g.op=.not then [gs.length] else []) := by
  unfold ix
  simp only [List.length_append,List.length_singleton,List.range_succ,List.filter_append]
  congr 1
  · apply List.filter_congr
    intro i hi
    rw [List.getD_append _ _ _ _ (List.mem_range.mp hi)]
  · by_cases h : g.op=.not <;> simp [h]

theorem ixRange {gs : List Gate} {j} (h : j∈ix gs) : j<gs.length :=
  List.mem_range.mp (List.mem_filter.mp h).1

theorem traceAdd (x : Fin m → Finset (Fin n)) (gs : List Gate) (g : Gate) :
    trace x (gs++[g])=trace x gs ++ (if g.op=.not then [val x (gs++[g]) (n+2+gs.length)] else []) := by
  unfold trace
  rw [ixAdd,List.map_append]
  congr 1
  · apply List.map_congr_left
    intro j hj
    exact old _ _ _ (by have := ixRange hj; omega)
  · split <;> rfl

theorem extendBack (gs : List Gate) (g : Gate) (h : ReadsBack (n+2) ⟨gs,0⟩)
    (ok : ∀ p∈g.inputs,p<n+2+gs.length) : ReadsBack (n+2) ⟨gs++[g],0⟩ := by
  intro j hj p hp
  simp only [List.length_append,List.length_singleton] at hj
  by_cases hj' : j<gs.length
  · apply h j hj' p
    simpa only [gateAt,List.getD_append _ _ _ _ hj'] using hp
  · obtain rfl : j=gs.length := by omega
    apply ok
    simpa [gateAt,List.getD_append_right _ _ _ _ (le_refl _)] using hp

noncomputable def Built (x : Fin m → Finset (Fin n)) (tr : List (Col m)) (k : ℕ) (S : Set (Col m)) :=
  ∃ gs : List Gate, FanInTwo ⟨gs,0⟩ ∧ ReadsBack (n+2) ⟨gs,0⟩ ∧ gs.length≤k ∧ trace x gs=tr ∧
    ∀ f∈S, ∃ p<n+2+gs.length, val x gs p=f
end WireFacts

section Compiler
open scoped Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
variable {n m : ℕ} {x : Fin m → Finset (Fin n)} {tr : List (Col m)} {k : ℕ} {S : Set (Col m)}

theorem Built.start : Built x [] 0 (base x) := by
  refine ⟨[],by simp [FanInTwo],by simp [ReadsBack],by simp,rfl,?_⟩
  intro f hf
  rcases hf with rfl|rfl|⟨a,rfl⟩
  · refine ⟨n,by simp,?_⟩
    funext i
    simp [val,Circuit.wires,raw]
  · refine ⟨n+1,by simp,?_⟩
    funext i
    simp [val,Circuit.wires,raw]
  · refine ⟨a.val,by have := a.isLt; simp; omega,?_⟩
    funext i
    change ((List.ofFn fun u : Fin n => decide (u∈x i)) ++ _).getD a.val false=_
    rw [List.getD_append _ _ _ _ (by simp)]
    simp [sing]

theorem Built.relax {K : ℕ} {T : Set (Col m)} (ih : Built x tr k S) (sz : k≤K) (sub : T⊆S) : Built x tr K T := by
  obtain ⟨gs,fan,back,le,trace,signal⟩ := ih
  exact ⟨gs,fan,back,le.trans sz,trace,fun f hf => signal f (sub hf)⟩

theorem Built.andGate {f z : Col m} (ih : Built x tr k S) (hf : f∈S) (hg : z∈S) : Built x tr (k+1) (insert (conj f z) S) := by
  obtain ⟨gs,fan,back,sz,ht,sig⟩ := ih
  obtain ⟨a,ha,ea⟩ := sig _ hf
  obtain ⟨b,hb,eb⟩ := sig _ hg
  let g : Gate := ⟨.and,[a,b]⟩
  refine ⟨gs++[g],?_,?_,by simpa using sz,?_,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with oj|nj
    · exact fan j oj
    · obtain rfl : j=g := List.mem_singleton.mp nj
      simp [g]
  · apply extendBack _ _ back
    simp_all [g]
  · rw [traceAdd]; simpa [g] using ht
  · intro f mem
    rcases mem with rfl|mem
    · refine ⟨n+2+gs.length,by simp,?_⟩
      funext i; rw [fresh]; simp [g,GateOp.eval,ea,eb,conj]
    · obtain ⟨p,hp,eq⟩ := sig _ mem
      exact ⟨p,by simp; omega,(old _ _ _ hp).trans eq⟩

theorem Built.orGate {f z : Col m} (ih : Built x tr k S) (hf : f∈S) (hg : z∈S) : Built x tr (k+1) (insert (disj f z) S) := by
  obtain ⟨gs,fan,back,sz,ht,sig⟩ := ih
  obtain ⟨a,ha,ea⟩ := sig _ hf
  obtain ⟨b,hb,eb⟩ := sig _ hg
  let g : Gate := ⟨.or,[a,b]⟩
  refine ⟨gs++[g],?_,?_,by simpa using sz,?_,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with oj|nj
    · exact fan j oj
    · obtain rfl : j=g := List.mem_singleton.mp nj
      simp [g]
  · apply extendBack _ _ back
    simp_all [g]
  · rw [traceAdd]; simpa [g] using ht
  · intro f mem
    rcases mem with rfl|mem
    · refine ⟨n+2+gs.length,by simp,?_⟩
      funext i; rw [fresh]; simp [g,GateOp.eval,ea,eb,disj]
    · obtain ⟨p,hp,eq⟩ := sig _ mem
      exact ⟨p,by simp; omega,(old _ _ _ hp).trans eq⟩

theorem Built.notGate {f : Col m} (ih : Built x tr k S) (hf : f∈S) : Built x (tr++[inv f]) (k+1) (insert (inv f) S) := by
  obtain ⟨gs,fan,back,sz,ht,sig⟩ := ih
  obtain ⟨a,ha,ea⟩ := sig _ hf
  let g : Gate := ⟨.not,[a]⟩
  have ev : val x (gs++[g]) (n+2+gs.length)=inv f := by
    funext i; rw [fresh]; simp [g,GateOp.eval,ea,inv]
  refine ⟨gs++[g],?_,?_,by simpa using sz,by simp [traceAdd,g,ht,ev],?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with old|new
    · exact fan j old
    · obtain rfl : j=g := List.mem_singleton.mp new
      simp [g]
  · apply extendBack _ _ back; simpa [g] using ha
  · intro f mem
    rcases mem with rfl|mem
    · exact ⟨_,by simp,ev⟩
    · obtain ⟨p,hp,eq⟩ := sig _ mem
      exact ⟨p,by simp; omega,(old _ _ _ hp).trans eq⟩

end Compiler

section Construction
open scoped Classical
variable {n m : ℕ} {x : Fin m → Finset (Fin n)} {tr : List (Col m)} {k : ℕ} {S : Set (Col m)}

noncomputable def Grow (x : Fin m → Finset (Fin n)) (tr : List (Col m)) (k : ℕ) (S : Set (Col m))
    (b : ℕ) (f : Col m) := ∃ T, Built x tr (k+b) T ∧ S⊆T ∧ f∈T

theorem batch {ι : Type} (s : Finset ι) (F : ι → Col m) (b : ℕ) (H : Built x tr k S)
    (make : ∀ {K T}, Built x tr K T → S⊆T → ∀ a∈s, Grow x tr K T b (F a)) :
    ∃ T, Built x tr (k+s.card*b) T ∧ S⊆T ∧ ∀ a∈s, F a∈T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simp⟩
  | @insert a s fresh ih =>
    obtain ⟨U,hU,sub,allU⟩ := ih (fun h st i hi => make h st i (Finset.mem_insert_of_mem hi))
    obtain ⟨T,hT,ut,hit⟩ := make hU sub a (Finset.mem_insert_self _ _)
    refine ⟨T,by simpa [Finset.card_insert_of_notMem fresh,Nat.add_mul,Nat.add_assoc] using hT,sub.trans ut,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hh
    · exact hit
    · exact ut (allU _ hh)

theorem allFold {ι : Type} (s : Finset ι) (F : ι → Col m) (H : Built x tr k S)
    (unit : (fun _ => true)∈S) (get : ∀ a∈s, F a∈S) :
    Grow x tr k S s.card (fun j => decide (∀ a∈s, F a j=true)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simpa using unit⟩
  | @insert a s fr ih =>
    obtain ⟨T,h,st,ft⟩ := ih (fun a ha => get a (Finset.mem_insert_of_mem ha))
    have g := Built.andGate h (st (get a (Finset.mem_insert_self _ _))) ft
    refine ⟨_,by simpa [Finset.card_insert_of_notMem fr,Nat.add_assoc] using g,st.trans (Set.subset_insert _ _),?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext j
    simp [conj, Bool.decide_and]

theorem anyFold {ι : Type} (s : Finset ι) (F : ι → Col m) (H : Built x tr k S)
    (unit : (fun _ => false)∈S) (get : ∀ a∈s, F a∈S) :
    Grow x tr k S s.card (fun j => decide (∃ a∈s, F a j=true)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simpa using unit⟩
  | @insert a s fr ih =>
    obtain ⟨T,h,st,ft⟩ := ih (fun a ha => get a (Finset.mem_insert_of_mem ha))
    have g := Built.orGate h (st (get a (Finset.mem_insert_self _ _))) ft
    refine ⟨_,by simpa [Finset.card_insert_of_notMem fr,Nat.add_assoc] using g,st.trans (Set.subset_insert _ _),?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext j
    simp [disj, Bool.decide_or]

end Construction
end PEqualNP.Outside.L_lib_1956_aux.Builders

namespace PEqualNP.Outside.L_lib_1956_aux.Builders
open Finset
open scoped Classical
noncomputable section
variable {m n : ℕ} {x : Fin m → Finset (Fin n)} {tr : List (Col m)} {k : ℕ} {S : Set (Col m)}

def mask {G h : ℕ} (atom : Fin G → Fin h → Col m) (g : Fin G) (p : Fin h → Bool) : Col m :=
  fun a => decide (∃ i, p i = true ∧ atom g i a = true)

theorem maskLibrary (G h : ℕ) (atom : Fin G → Fin h → Col m)
    (H : Built x tr k S) (zero : (fun _ => false) ∈ S) (atoms : ∀ g i, atom g i ∈ S) :
    ∃ T, Built x tr (k+G*2^h*h) T ∧ S ⊆ T ∧ ∀ g p, mask atom g p ∈ T := by
  let pairs := (univ : Finset (Fin G × (Fin h → Bool)))
  obtain ⟨T,ht,st,all⟩ := batch pairs (fun v => mask atom v.1 v.2) h H (by
    intro k' U HU su v _
    let choices := (univ : Finset (Fin h)).filter (fun i => v.2 i = true)
    obtain ⟨V,hV,uv,hit⟩ := anyFold choices (atom v.1) HU (su zero) (fun i _ => su (atoms _ i))
    refine ⟨V,hV.relax (Nat.add_le_add_left (le_trans (card_filter_le ..) (by simp)) _) Set.Subset.rfl,uv,?_⟩
    convert hit using 1
    funext a
    simp [choices,mask])
  exact ⟨T,by simpa [pairs] using ht,st,fun g p => all (g,p) (by simp [pairs])⟩

def rowPiece {G h : ℕ} (atom : Fin G → Fin h → Col m) (top : ℕ → Col m)
    (pat : ℕ → Fin G → Fin h → Bool) (u : ℕ) : Col m :=
  conj (top u) (fun a => decide (∃ g, mask atom g (pat u g) a = true))

theorem compileRows {G h : ℕ} (atom : Fin G → Fin h → Col m) (top : ℕ → Col m)
    (pat : ℕ → Fin G → Fin h → Bool) (u : ℕ)
    (H : Built x tr k S) (zero : (fun _ => false) ∈ S)
    (tops : ∀ i < u, top i ∈ S) (lib : ∀ g p, mask atom g p ∈ S) :
    Grow x tr k S (u*(G+2)) (fun a => decide (∃ i < u, rowPiece atom top pat i a = true)) := by
  obtain ⟨T,ht,st,all⟩ := batch (range u) (rowPiece atom top pat) (G+1) H (by
    intro k' U HU su i hi
    obtain ⟨V,hV,uv,hit⟩ := anyFold (univ : Finset (Fin G)) (fun g => mask atom g (pat i g)) HU
      (su zero) (fun g _ => su (lib _ _))
    simp only [card_univ,Fintype.card_fin,mem_univ,true_and] at hV hit
    have new := Built.andGate hV (uv (su (tops i (mem_range.mp hi)))) hit
    refine ⟨_,by simpa [Nat.add_assoc] using new,uv.trans (Set.subset_insert _ _),?_⟩
    exact Set.mem_insert _ _)
  obtain ⟨U,hu,tu,hit⟩ := anyFold (range u) _ ht (st zero) all
  exact ⟨U,by convert hu using 1; simp [Nat.mul_add]; ring,st.trans tu,by simpa using hit⟩

theorem addXor {f g : Col m} (H : Built x tr k S) (hf : f ∈ S) (hg : g ∈ S) :
    ∃ T tr', Built x tr' (k+4) T ∧ S ⊆ T ∧ (fun a => xor (f a) (g a)) ∈ T := by
  let U := insert (conj f g) S
  have hu : Built x tr (k+1) U := H.andGate hf hg
  have hv := hu.notGate (Set.mem_insert _ _)
  have hw := hv.orGate (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hf))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg))
  have ht := hw.andGate (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  refine ⟨_,_,ht,?_,?_⟩
  · intro v hv
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hv)))
  · apply Set.mem_insert_iff.mpr
    left; funext a
    cases e : f a <;> cases e' : g a <;> simp [conj,disj,inv,e,e']

end
end PEqualNP.Outside.L_lib_1956_aux.Builders

namespace PEqualNP.Outside.L_lib_1956_aux.Builders
open scoped Classical
noncomputable section

def atomAt {G h k : ℕ} (L : ℕ) (g : Fin G) (i : Fin h) : Col k :=
  fun a => decide (a.val % L = g.val*h+i.val)
def topAt {k : ℕ} (L u : ℕ) : Col k := fun a => decide (a.val/L=u)
def patternAt {k G h : ℕ} (L : ℕ) (F : Col k) (u : ℕ) (g : Fin G) (i : Fin h) :=
  if e : u*L+g.val*h+i.val < k then F ⟨_,e⟩ else false

theorem coverValue {k G h L U : ℕ} (hL : 0<L) (hh : 0<h) (cover : L≤G*h)
    (F : Col k) (supp : ∀ a : Fin k, U≤a.val/L → F a=false) :
    (fun a => decide (∃ u < U, rowPiece (atomAt (G:=G) (h:=h) L) (topAt L)
      (patternAt L F) u a = true)) = F := by
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,rowPiece,conj,Bool.and_eq_true,topAt,mask,atomAt]
  constructor
  · rintro ⟨u,hu,eu,g,i,pat,lo⟩
    have rebuild : u*L+g.val*h+i.val = a.val := by
      rw [Nat.add_assoc,← lo,← eu,Nat.mul_comm]
      exact Nat.div_add_mod _ _
    simpa [patternAt,rebuild,a.isLt] using pat
  · intro yes
    have hu : a.val/L < U := by
      by_contra! e
      simp [supp a e] at yes
    let b := a.val % L
    have hb : b < G*h := (Nat.mod_lt _ hL).trans_le cover
    have hg : b/h<G := (Nat.div_lt_iff_lt_mul hh).mpr hb
    let g : Fin G := ⟨b/h,hg⟩
    let i : Fin h := ⟨b%h,Nat.mod_lt _ hh⟩
    have lo : a.val % L=g.val*h+i.val := by
      dsimp [g,i,b]; rw [Nat.mul_comm,Nat.div_add_mod]
    refine ⟨_,hu,rfl,g,i,?_,lo⟩
    have rebuild : (a.val/L)*L+g.val*h+i.val = a.val := by
      rw [Nat.add_assoc,← lo,Nat.mul_comm,Nat.div_add_mod]
    simpa [patternAt,rebuild,a.isLt] using yes
end
end PEqualNP.Outside.L_lib_1956_aux.Builders

namespace PEqualNP.Outside.L_lib_1956_aux.Builders
open Finset
open scoped Classical
noncomputable section

def inputMask (t k : ℕ) (a : Fin k) := (univ : Finset (Fin t)).filter fun j => a.val.testBit j.val
def bitCol {k : ℕ} (i : ℕ) : Col k := fun a => a.val.testBit i

theorem allNot {t k : ℕ} (s : Finset (Fin t)) :
    ∃ tr S, Built (inputMask t k) tr s.card S ∧ base (inputMask t k) ⊆ S ∧
      ∀ i ∈ s, inv (bitCol i.val) ∈ S := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],_,by simpa using (Built.start (x := inputMask t k)),Set.Subset.rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨tr,S,hs,baseS,old⟩ := ih
    have hpos : bitCol i.val ∈ S := by
      apply baseS; right;right; refine ⟨i,?_⟩; funext a; simp [sing,inputMask,bitCol]
    have hn := hs.notGate hpos
    refine ⟨_,_,by simpa [card_insert_of_notMem hi] using hn,baseS.trans (Set.subset_insert _ _),?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (old _ hj)

theorem allLiterals (t k : ℕ) (lower : k ≤ 2^t) :
    ∃ tr S, Built (inputMask t k) tr t S ∧ base (inputMask t k) ⊆ S ∧
      ∀ i : ℕ, bitCol i ∈ S ∧ inv (bitCol i) ∈ S := by
  obtain ⟨tr,S,hs,b,neg⟩ := allNot (k:=k) (univ : Finset (Fin t))
  refine ⟨tr,S,by simpa using hs,b,?_⟩
  intro i
  by_cases hi : i<t
  · refine ⟨b (Or.inr (Or.inr ⟨⟨i,hi⟩,?_⟩)),neg ⟨i,hi⟩ (mem_univ _)⟩
    funext a; simp [sing,inputMask,bitCol]
  · have val : bitCol (k:=k) i = (fun _ => false) := by
      funext a
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt
        (lower.trans (Nat.pow_le_pow_right (by decide) (by omega))))
    rw [val]
    exact ⟨b (Or.inl rfl),b (Or.inr (Or.inl rfl))⟩

theorem equalityGate {t k cost : ℕ} {tr S} (H : Built (inputMask t k) tr cost S)
    (zero : (fun _ => false) ∈ S) (one : (fun _ => true) ∈ S)
    (v : Fin k → ℕ) (fit : ∀ a, v a < 2^t)
    (lit : ∀ i : Fin t, (fun a => (v a).testBit i.val) ∈ S ∧ inv (fun a => (v a).testBit i.val) ∈ S)
    (b : ℕ) : Grow (inputMask t k) tr cost S t (fun a => decide (v a=b)) := by
  by_cases hb : b < 2^t
  · let F (i : Fin t) : Col k := if b.testBit i.val then (fun a => (v a).testBit i.val)
      else inv (fun a => (v a).testBit i.val)
    obtain ⟨T,ht,st,hit⟩ := allFold (univ : Finset (Fin t)) F H one (fun i _ => by
      dsimp [F]; split
      · exact (lit i).1
      · exact (lit i).2)
    refine ⟨T,by simpa using ht,st,?_⟩
    convert hit using 1
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    simp only [mem_univ,true_implies]
    constructor
    · intro h i
      by_cases e : b.testBit i.val <;> simp [F,inv,e,h]
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases e : i<t
      · have hh := h ⟨i,e⟩
        by_cases w : b.testBit i <;> simpa [F,inv,w] using hh
      · have p := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt e)
        rw [Nat.testBit_lt_two_pow ((fit a).trans_le p),Nat.testBit_lt_two_pow (hb.trans_le p)]
  · refine ⟨S,H.relax (by omega) Set.Subset.rfl,Set.Subset.rfl,?_⟩
    have z : (fun a => decide (v a=b)) = (fun _ => false) := by
      funext a; simp [show v a ≠ b by have := fit a; omega]
    simpa [z] using zero

theorem selectors (t k q G h U : ℕ) (lower : k ≤ 2^t) :
    ∃ tr S, Built (inputMask t k) tr (t+(G*h)*t+U*t) S ∧ base (inputMask t k) ⊆ S ∧
      (∀ g : Fin G, ∀ i : Fin h, (fun a => decide (a.val % 2^q=g.val*h+i.val)) ∈ S) ∧
      ∀ u < U, (fun a => decide (a.val/2^q=u)) ∈ S := by
  obtain ⟨tr,S,hs,b,lit⟩ := allLiterals t k lower
  let atom (p : Fin G × Fin h) : Col k := fun a => decide (a.val % 2^q=p.1.val*h+p.2.val)
  have z : (fun _ => false) ∈ S := b (Or.inl rfl)
  have o : (fun _ => true) ∈ S := b (Or.inr (Or.inl rfl))
  obtain ⟨T,ht,st,atomT⟩ := batch (univ : Finset (Fin G × Fin h)) atom t hs (by
    intro cost S' hS' incl p _
    apply equalityGate hS' (incl z) (incl o) (fun a => a.val % 2^q)
    · intro a; exact (Nat.mod_le ..).trans_lt (a.isLt.trans_le lower)
    · intro i
      by_cases hi : i.val < q
      · simp only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
        exact ⟨incl (lit i.val).1,incl (lit i.val).2⟩
      · simp [Nat.testBit_mod_two_pow,hi]
        exact ⟨incl z,incl o⟩)
  obtain ⟨V,hv,tv,topV⟩ := batch (range U) (fun u a => decide (a.val/2^q=u)) t ht (by
    intro cost S' hS' incl u _
    apply equalityGate hS' (incl (st z)) (incl (st o)) (fun a => a.val/2^q)
    · intro a; exact (Nat.div_le_self ..).trans_lt (a.isLt.trans_le lower)
    · intro i
      simp only [Nat.testBit_div_two_pow]
      exact
        (And.intro (incl (st (lit (i.val+q)).1)) (incl (st (lit (i.val+q)).2)) : bitCol (i.val+q) ∈ S' ∧ inv (bitCol (i.val+q)) ∈ S'))
  refine ⟨_,_,by simpa using hv,b.trans (st.trans tv),fun g i => tv (atomT (g,i) (mem_univ _)),?_⟩
  simpa using topV
end
end PEqualNP.Outside.L_lib_1956_aux.Builders

namespace PEqualNP.Outside.L_lib_1956_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def step (w : List Bool) (g : Gate) : List Bool := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def mv (ψ : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map ψ⟩

theorem step_len (gs : List Gate) (w : List Bool) : (gs.foldl step w).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih => simp [List.foldl_append, step, ih]; omega

theorem step_pre (gs : List Gate) (w : List Bool) {i : ℕ} (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, step,
      List.getD_append _ _ _ _ (by rw [step_len]; omega), ih]

theorem rename (n L : ℕ) (z w0 : List Bool) (hz : z.length = n) (hL : w0.length = L) (φ : ℕ → ℕ)
    (hφ : ∀ i < n, φ i < w0.length ∧ w0.getD (φ i) false = z.getD i false)
    (gs : List Gate) (back : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨.or,[]⟩).inputs, i < n + j) :
    ∀ i < n + gs.length, ((gs.map (mv (fun i => if i < n then φ i else i - n + L))).foldl step w0).getD
      ((fun i => if i < n then φ i else i - n + L) i) false = (gs.foldl step z).getD i false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro i hi
    simp only [List.length_nil, add_zero] at hi
    simp only [List.map_nil, List.foldl_nil, hi, ite_true]
    exact (hφ i hi).2
  | append_singleton gs g ih =>
    have ih' := ih (fun j hj i hi => back j (by simp; omega) i (by rwa [List.getD_append _ _ _ _ hj]))
    intro i hi
    have l1 := step_len (gs.map (mv (fun i => if i < n then φ i else i - n + L))) w0
    have l2 := step_len gs z
    simp only [List.length_map] at l1
    simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
      List.foldl_nil, step]
    by_cases h : i < n + gs.length
    · have hp : (if i < n then φ i else i - n + L) < w0.length + gs.length := by
        split_ifs with h' <;> [have := (hφ i h').1; skip] <;> omega
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      exact ih' i h
    · have e : i = n + gs.length := by simp at hi; omega
      subst e
      have e2 : (if n + gs.length < n then φ (n + gs.length) else n + gs.length - n + L) =
          ((gs.map (mv (fun i => if i < n then φ i else i - n + L))).foldl step w0).length := by
        rw [l1, if_neg (by omega)]; omega
      rw [e2, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self,
        List.getD_append_right _ _ _ _ (by omega), show n + gs.length - (gs.foldl step z).length = 0 by omega]
      simp only [List.getD_cons_zero, mv, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hb := back gs.length (by simp) p (by simpa using hp)
      exact ih' p hb

def Fits {X : Type} (n : ℕ) (row : X → List Bool) (x : X → Bool) (b : ℕ) : Prop :=
  ∃ C : Circuit, (FanInTwo C ∧ ReadsBack n C) ∧ C.size ≤ b ∧
    ∃ p : Fin (n+C.size), ∀ r, (C.wires (row r)).getD p.val false = x r

theorem Fits.mono {X : Type} {n : ℕ} {row : X → List Bool} {x : X → Bool} {b c : ℕ}
    (h : Fits n row x b) (e : b ≤ c) : Fits n row x c := by
  obtain ⟨C,l,s,p⟩ := h; exact ⟨C,l,s.trans e,p⟩

theorem wires_step (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem gateAt_app (l1 l2 : List Gate) (j : ℕ) :
    gateAt ⟨l1 ++ l2, 0⟩ j = if j < l1.length then gateAt ⟨l1,0⟩ j else gateAt ⟨l2,0⟩ (j - l1.length) := by
  unfold gateAt
  split_ifs with h
  · exact List.getD_append _ _ _ _ h
  · exact List.getD_append_right _ _ _ _ (by omega)

theorem gateAt_map (l : List Gate) (ψ : ℕ → ℕ) (j : ℕ) :
    gateAt ⟨l.map (mv ψ), 0⟩ j = mv ψ (gateAt ⟨l,0⟩ j) := by
  unfold gateAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl

theorem compose {X : Type} {n : ℕ} {row : X → List Bool} (hrow : ∀ r, (row r).length = n)
    {h x : X → Bool} {u v : ℕ} (hh : Fits n row h u) (hx : Fits (n+1) (fun r => row r ++ [h r]) x v) :
    Fits n row x (u+v) := by
  obtain ⟨C1,⟨f1,b1⟩,s1,p1,e1⟩ := hh
  obtain ⟨C2,⟨f2,b2⟩,s2,q,e2⟩ := hx
  let φ := fun i => if i < n then i else p1.val
  let ψ := fun i => if i < n+1 then φ i else i - (n+1) + (n + C1.size)
  let C : Circuit := ⟨C1.gates ++ C2.gates.map (mv ψ), 0⟩
  have len1 (r : X) : (C1.wires (row r)).length = n + C1.size := by
    rw [wires_step, step_len, hrow]; rfl
  have key (r : X) := rename (n+1) (n + C1.size) (row r ++ [h r]) (C1.wires (row r)) (by simp [hrow]) (len1 r) φ (by
      intro i hi
      by_cases hin : i < n
      · simp only [φ, hin, ite_true, len1]
        refine ⟨by omega, ?_⟩
        rw [wires_step, step_pre _ _ (by rw [hrow]; exact hin), List.getD_append _ _ _ _ (by rw [hrow]; exact hin)]
      · simp only [φ, hin, ite_false, len1]
        refine ⟨p1.isLt, ?_⟩
        rw [e1 r, List.getD_append_right _ _ _ _ (by rw [hrow]; omega)]
        simp [hrow, show i = n by omega])
    C2.gates (fun j hj i hi => b2 j hj i hi)
  have wC (r : X) : C.wires (row r) = (C2.gates.map (mv ψ)).foldl step (C1.wires (row r)) := by
    simp only [C, wires_step, List.foldl_append]
  have szC : C.size = C1.size + C2.size := by simp [C, Circuit.size]
  refine ⟨C, ⟨?_, ?_⟩, by rw [szC]; exact Nat.add_le_add s1 s2, ⟨ψ q.val, ?_⟩, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with g1|g2
    · exact f1 g g1
    · obtain ⟨g0,m0,rfl⟩ := List.mem_map.mp g2
      simpa [mv] using f2 g0 m0
  · intro j hj i hi
    rw [gateAt_app] at hi
    split_ifs at hi with hj1
    · exact (b1 j hj1 i hi).trans_le (by omega)
    · rw [gateAt_map] at hi
      simp only [mv, List.mem_map] at hi
      obtain ⟨i0,m0,rfl⟩ := hi
      have hj2 : j - C1.gates.length < C2.gates.length := by simp [C] at hj; omega
      have := b2 _ hj2 i0 m0
      simp only [ψ, φ]
      split_ifs <;> simp [Circuit.size] at * <;> omega
  · rw [szC]; simp only [ψ, φ]; have := q.isLt; split_ifs <;> simp [Circuit.size] at * <;> omega
  · intro r
    rw [wC]
    have := key r q.val (by have := q.isLt; simpa [Circuit.size] using this)
    rw [this, ← wires_step, e2 r]

theorem lift {X : Type} {n : ℕ} {row : X → List Bool} (hrow : ∀ r, (row r).length = n)
    (h : X → Bool) {x : X → Bool} {v : ℕ} (hx : Fits n row x v) :
    Fits (n+1) (fun r => row r ++ [h r]) (fun r => h r || x r) (v+1) := by
  obtain ⟨C1,⟨f1,b1⟩,s1,p1,e1⟩ := hx
  let ψ := fun i => if i < n then i else i - n + (n+1)
  let C : Circuit := ⟨C1.gates.map (mv ψ) ++ [⟨.or, [n, ψ p1.val]⟩], 0⟩
  have key (r : X) := rename n (n+1) (row r) (row r ++ [h r]) (hrow r) (by simp [hrow]) (fun i => i) (by
      intro i hi
      refine ⟨by simp [hrow]; omega, ?_⟩
      rw [List.getD_append _ _ _ _ (by rw [hrow]; exact hi)])
    C1.gates (fun j hj i hi => b1 j hj i hi)
  have szC : C.size = C1.size + 1 := by simp [C, Circuit.size]
  refine ⟨C, ⟨?_, ?_⟩, by rw [szC]; omega, ⟨⟨n+1+C1.size, by rw [szC]; omega⟩, ?_⟩⟩
  · intro g hg
    rcases List.mem_append.mp hg with g1|g2
    · obtain ⟨g0,m0,rfl⟩ := List.mem_map.mp g1
      simpa [mv] using f1 g0 m0
    · simp at g2; subst g2; simp
  · intro j hj i hi
    rw [gateAt_app] at hi
    split_ifs at hi with hj1
    · rw [gateAt_map] at hi
      simp only [mv, List.mem_map] at hi
      obtain ⟨i0,m0,rfl⟩ := hi
      have := b1 j (by simpa using hj1) i0 m0
      simp only [ψ]; split_ifs <;> omega
    · simp [C] at hj
      have ej : j = C1.gates.length := by simp at hj1; omega
      subst ej
      simp [gateAt] at hi
      have := p1.isLt
      simp only [ψ] at hi
      rcases hi with rfl|rfl
      · omega
      · split_ifs <;> simp [Circuit.size] at * <;> omega
  · intro r
    simp only [C, wires_step, List.foldl_append, List.foldl_cons, List.foldl_nil, step]
    have l0 := step_len (C1.gates.map (mv ψ)) (row r ++ [h r])
    have lr : (row r ++ [h r]).length = n+1 := by simp [hrow]
    rw [lr] at l0
    simp only [List.length_map] at l0
    rw [List.getD_append_right _ _ _ _ (by simp [Circuit.size]; omega),
      show n + 1 + C1.size - ((C1.gates.map (mv ψ)).foldl step (row r ++ [h r])).length = 0 by
        rw [l0]; simp [Circuit.size]]
    simp only [List.getD_cons_zero, List.map_cons, List.map_nil, GateOp.eval]
    have kk := key r p1.val (by have := p1.isLt; simpa [Circuit.size] using this)
    rw [kk, ← wires_step, e1 r, step_pre _ _ (by simp [hrow]),
      List.getD_append_right _ _ _ _ (by rw [hrow])]
    simp [hrow]

end PEqualNP.Outside.L_lib_1956_aux

namespace PEqualNP.Outside.L_lib_1956_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

theorem count_fits {X : Type} [Fintype X] {n : ℕ} (row : X → List Bool) (hrow : ∀ r, (row r).length = n)
    (d0 : ℕ) (hd0 : d0 < n) (hz : ∀ r, (row r).getD d0 false = false) (b : ℕ)
    (F : Finset (X → Bool)) (hF : ∀ f ∈ F, Fits n row f b) : F.card ≤ 17^(2*b+2)*(n+b)^(b+2) := by
  classical
  let env (r : X) (i : Fin n) := (row r).getD i.val false
  have er (r : X) : List.ofFn (env r) = row r := by
    simp only [env]; rw [ofFn_getD_pad _ _ _ (by rw [hrow])]; simp [hrow]
  have p := count_pairs env ⟨d0,hd0⟩ hz b (F.image (fun f => (f,f))) (by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨C,⟨fan,_⟩,sz,p,hp⟩ := hF f hf
    exact ⟨C,fan,sz,p.val,p.val,by funext r; rw [er]; exact hp r,by funext r; rw [er]; exact hp r⟩)
  rwa [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h)] at p

end PEqualNP.Outside.L_lib_1956_aux

namespace PEqualNP.Outside.L_lib_1956_aux.Builders
open Finset
open scoped Classical
noncomputable section
variable {m n : ℕ} {x : Fin m → Finset (Fin n)} {tr : List (Col m)} {k : ℕ} {S : Set (Col m)}

theorem compileRowsOn {G h : ℕ} (atom : Fin G → Fin h → Col m) (top : ℕ → Col m)
    (pat : ℕ → Fin G → Fin h → Bool) (s : Finset ℕ)
    (H : Built x tr k S) (zero : (fun _ => false) ∈ S)
    (tops : ∀ i ∈ s, top i ∈ S) (lib : ∀ g p, mask atom g p ∈ S) :
    Grow x tr k S (s.card*(G+2)) (fun a => decide (∃ i ∈ s, rowPiece atom top pat i a = true)) := by
  obtain ⟨T,ht,st,all⟩ := batch s (rowPiece atom top pat) (G+1) H (by
    intro k' U HU su i hi
    obtain ⟨V,hV,uv,hit⟩ := anyFold (univ : Finset (Fin G)) (fun g => mask atom g (pat i g)) HU
      (su zero) (fun g _ => su (lib _ _))
    simp only [card_univ,Fintype.card_fin,mem_univ,true_and] at hV hit
    have new := Built.andGate hV (uv (su (tops i hi))) hit
    refine ⟨_,by simpa [Nat.add_assoc] using new,uv.trans (Set.subset_insert _ _),?_⟩
    exact Set.mem_insert _ _)
  obtain ⟨U,hu,tu,hit⟩ := anyFold s _ ht (st zero) all
  exact ⟨U,by convert hu using 1; simp [Nat.mul_add]; ring,st.trans tu,by simpa using hit⟩

theorem coverValueOn {k G h L : ℕ} (hL : 0<L) (hh : 0<h) (cover : L≤G*h) (s : Finset ℕ)
    (F : Col k) (supp : ∀ a : Fin k, a.val/L ∉ s → F a=false) :
    (fun a => decide (∃ u ∈ s, rowPiece (atomAt (G:=G) (h:=h) L) (topAt L)
      (patternAt L F) u a = true)) = F := by
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,rowPiece,conj,Bool.and_eq_true,topAt,mask,atomAt]
  constructor
  · rintro ⟨u,hu,eu,g,i,pat,lo⟩
    have rebuild : u*L+g.val*h+i.val = a.val := by
      rw [Nat.add_assoc,← lo,← eu,Nat.mul_comm]
      exact Nat.div_add_mod _ _
    simpa [patternAt,rebuild,a.isLt] using pat
  · intro yes
    have hu : a.val/L ∈ s := by
      by_contra! e
      simp [supp a e] at yes
    let b := a.val % L
    have hb : b < G*h := (Nat.mod_lt _ hL).trans_le cover
    have hg : b/h<G := (Nat.div_lt_iff_lt_mul hh).mpr hb
    let g : Fin G := ⟨b/h,hg⟩
    let i : Fin h := ⟨b%h,Nat.mod_lt _ hh⟩
    have lo : a.val % L=g.val*h+i.val := by
      dsimp [g,i,b]; rw [Nat.mul_comm,Nat.div_add_mod]
    refine ⟨_,hu,rfl,g,i,?_,lo⟩
    have rebuild : (a.val/L)*L+g.val*h+i.val = a.val := by
      rw [Nat.add_assoc,← lo,Nat.mul_comm,Nat.div_add_mod]
    simpa [patternAt,rebuild,a.isLt] using yes

theorem blockFit {t k q G h U : ℕ} (lower : k ≤ 2^t) (hh : 0<h) (cover : 2^q ≤ G*h)
    (s : Finset ℕ) (sU : ∀ i ∈ s, i < U) (F : Table k) (supp : ∀ a : Fin k, a.val/2^q ∉ s → F a = false) :
    Fits (t+2) (fun a : Fin k => List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]) F
      (t+G*h*t+U*t+G*2^h*h+s.card*(G+2)) := by
  have hl : 0 < 2^q := by positivity
  obtain ⟨tr,S,hs,baseS,atoms,tops⟩ := selectors t k q G h U lower
  have z : (fun _ => false) ∈ S := baseS (Or.inl rfl)
  obtain ⟨T,ht,st,lib⟩ := maskLibrary G h (atomAt (2^q)) hs z atoms
  obtain ⟨A,ha,ta,fa⟩ := compileRowsOn (atomAt (2^q)) (topAt (2^q)) (patternAt (2^q) F) s ht (st z)
    (fun i hi => st (tops i (sU i hi))) lib
  rw [coverValueOn hl hh cover s F supp] at fa
  obtain ⟨gs,legal,back,size,_,mem⟩ := ha
  obtain ⟨i,ib,fi⟩ := mem F fa
  have eqRaw (a : Fin k) : raw (inputMask t k) a = List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true] := by
    simp [raw,inputMask]
  exact ⟨⟨gs,0⟩,⟨legal,back⟩,le_trans size (le_of_eq (by ring)),⟨i,ib⟩,
    fun a => by simpa only [val,eqRaw] using congrFun fi a⟩

theorem forkBuild {t k q G h U c m : ℕ} (lower : k ≤ 2^t) (hh : 0<h) (cover : 2^q ≤ G*h)
    (cdef : c = m/2^q) (cU : c < U) (kU : k ≤ U*2^q) (f g : Table k) (ag : Agree m f g) :
    let raw := fun a : Fin k => List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]
    let hf := fun a : Fin k => if a.val < m then false else f a
    let lib := t+G*h*t+U*t+G*2^h*h
    Fits (t+2) raw hf (lib+(U-c)*(G+2)) ∧
    Fits (t+3) (fun a => raw a ++ [hf a]) f (lib+(c+1)*(G+2)+1) ∧
    Fits (t+3) (fun a => raw a ++ [hf a]) g (lib+(c+1)*(G+2)+1) := by
  intro raw hf lib
  have hl : 0 < 2^q := by positivity
  have hrow (a : Fin k) : (raw a).length = t+2 := by simp [raw]
  have low (a : Fin k) (e : a.val < m) : a.val/2^q < c+1 := by
    rw [cdef]; exact Nat.lt_succ_of_le (Nat.div_le_div_right e.le)
  have part (F : Table k) (eq : ∀ a : Fin k, m ≤ a.val → F a = f a) :
      Fits (t+3) (fun a => raw a ++ [hf a]) F (lib+(c+1)*(G+2)+1) := by
    have b := blockFit (U:=U) lower hh cover (range (c+1)) (fun i hi => by simp at hi; omega)
      (fun a => if a.val < m then F a else false) (by
        intro a ha
        by_cases e : a.val < m
        · exact absurd (mem_range.mpr (low a e)) ha
        · simp [e])
    rw [card_range] at b
    have := lift hrow hf b
    convert this using 2
    rename_i a
    by_cases e : a.val < m
    · simp [hf, e]
    · simp [hf, e, eq a (by omega)]
  refine ⟨?_, part f (fun _ _ => rfl), part g (fun a e => (ag a e).symm)⟩
  have b := blockFit (U:=U) lower hh cover (Ico c U) (fun i hi => (mem_Ico.mp hi).2) hf (by
    intro a ha
    by_cases e : a.val < m
    · simp [hf, e]
    · exfalso; apply ha; apply mem_Ico.mpr
      refine ⟨by rw [cdef]; exact Nat.div_le_div_right (by omega), ?_⟩
      exact (Nat.div_lt_iff_lt_mul hl).mpr (a.isLt.trans_le kU))
  rwa [Nat.card_Ico] at b

end
end PEqualNP.Outside.L_lib_1956_aux.Builders

namespace PEqualNP.Outside.L_lib_1956_aux.Builders
open Finset

theorem price2 {d D t G h U c m k L : ℕ} (Ddef : D=100*d) (dpos : 16≤d) (tp : 1≤t)
    (h1 : 2*D*t ≤ (2*D+1)*h) (h2 : 3*(2*D+1)*h ≤ L) (gcap : G*h ≤ L+h)
    (hL : h≤L) (row : U*L ≤ k+L) (cm : c*L ≤ m) (cU : c ≤ U)
    (large : D*t^2 ≤ L) (dL : 2*(D+1)≤L) (sq : L^2 ≤ k)
    (lib : 2*L^2*2^h ≤ 2*k) (mcap : 2*m+2*(k/d) ≤ k+1) (kd : k < d*(k/d) + d) :
    (t+G*h*t+U*t+G*2^h*h+(U-c)*(G+2)) + 2*(t+G*h*t+U*t+G*2^h*h+(c+1)*(G+2)+1) ≤ 3*k/(2*t) := by
  obtain ⟨V,rfl⟩ : ∃ V, U = V + c := ⟨U-c, by omega⟩
  rw [Nat.add_sub_cancel]
  have first : 2*D*t*(G+2) ≤ (2*D+1)*(L+3*h) := calc
    _ ≤ ((2*D+1)*h)*(G+2) := Nat.mul_le_mul_right _ h1
    _ = (2*D+1)*(G*h+2*h) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have rt : D*t*(G+2) ≤ (D+1)*L := by nlinarith only [first,h2]
  have W : (V+2*c+2)*L ≤ k+m+3*L := by nlinarith only [row,cm]
  have r1 := Nat.mul_le_mul_right (V+2*c+2) rt
  have r2 := Nat.mul_le_mul_left (D+1) W
  have lk : L ≤ k := (Nat.le_self_pow (by norm_num) L).trans sq
  have dtt : D*t ≤ L := by have := Nat.mul_le_mul_left (D*t) tp; nlinarith only [large, this]
  have gh : G*h ≤ 2*L := by linarith
  have b1 := Nat.mul_le_mul large gh
  have b2 := Nat.mul_le_mul_right (V+c) large
  have b3 := Nat.mul_le_mul dtt gh
  have b4 := Nat.mul_le_mul_right (2^h) b3
  have b5 : (D+1)*L*2 ≤ k := by have := Nat.mul_le_mul_right L dL; nlinarith only [this, sq]
  have b6 : 200*k ≤ 200*d*(k/d) + 200*d := by linarith
  have b7 : D*t*t ≤ L := by linarith
  have budget : D*t*((t+G*h*t+(V+c)*t+G*2^h*h+V*(G+2)) + 2*(t+G*h*t+(V+c)*t+G*2^h*h+(c+1)*(G+2)+1))
      ≤ (D+1)*(k+m+3*L) + 3*(L+2*k+(k+L)+2*k) + 2*D*t := by
    nlinarith only [r1, r2, b1, b2, b4, lib, sq, b7, row]
  apply (Nat.le_div_iff_mul_le (by omega : 0<2*t)).mpr
  have m2 := Nat.mul_le_mul_left D mcap
  subst D
  have goal' : d*((t+G*h*t+(V+c)*t+G*2^h*h+V*(G+2) + 2*(t+G*h*t+(V+c)*t+G*2^h*h+(c+1)*(G+2)+1))*(2*t)) ≤ d*(3*k) := by
    nlinarith only [budget, m2, b6, b5, lk, dtt, dL, mcap]
  exact Nat.le_of_mul_le_mul_left goal' (by omega)

theorem cube_le_pow {q : ℕ} (hq : 10≤q) : q^3 ≤ 2^q := by
  induction q,hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ (2:ℕ)]
    nlinarith [Nat.mul_le_mul_left (q*q) hq,Nat.mul_le_mul_left q hq]

set_option maxHeartbeats 4000000 in
theorem main : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ d : Nat, 16 ≤ d → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
    let name := Fin k → Bool
    let s := 3*k/(2*t)
    let raw := fun r : Fin k => List.ofFn (fun i : Fin t => r.val.testBit i.val) ++ [false,true]
    let legal := fun n (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack n C
    let fits := fun (n : Nat) (row : Fin k → List Bool) (x : name) (b : Nat) =>
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal n C ∧ C.size ≤ b ∧
        ∃ p : Fin (n+C.size), ∀ r, (C.wires (row r)).getD p.val false = x r
    let alone := fits (t+2) raw
    let price := fun x => sInf {b : Nat | alone x b}
    let withPort := fun (h : name) => fits (t+3) (fun r => raw r ++ [h r])
    let fork := fun h x y => ∃ u v w : Nat,
      u+v+w ≤ s ∧ alone h u ∧ withPort h x v ∧ withPort h y w
    let pairs : Finset (name × name) := Finset.univ
    let reached := fun (H : Finset name) => pairs.filter (fun z =>
      z.1 ≠ z.2 ∧ (d-1)*k ≤ d*t*price z.1 ∧ (d-1)*k ≤ d*t*price z.2 ∧
        ∃ h ∈ H, fork h z.1 z.2)
    (∀ H, (reached H).card ≤ H.card * 2^(k+3*(k/d))) ∧
      ∃ H, H.card ≤ 2^(k/2+k/d) ∧ 2^(k+k/2-2*(k/d)) ≤ (reached H).card) := by
  classical
  intro d hd
  let D := 100*d
  let A := 10*D
  let Q := 1000*D^3+10
  refine ⟨2^(A*Q),?_⟩
  intro k t hK klo khi name s raw legal fits alone price withPort fork pairs reached
  have ht : A*Q ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hK.trans khi)
  have dp : 100≤D := by dsimp [D]; omega
  have ap : 0<A := by dsimp [A]; omega
  let q := t/A
  have qge : Q≤q := (Nat.le_div_iff_mul_le ap).mpr (by simpa [Nat.mul_comm] using ht)
  have qp : 10≤q := by dsimp [Q] at qge; omega
  have qt : q*A≤t := Nat.div_mul_le_self _ _
  have tm : t<(q+1)*A := by
    exact (Nat.div_lt_iff_lt_mul ap).mp (show t/A<q+1 by omega)
  let L := 2^q
  have pL : 0<L := by dsimp [L]; positivity
  have large : D*t^2 ≤ L := by
    have tC : t ≤ 2*q*A := by nlinarith [Nat.mul_le_mul_right A (show 1≤q by omega)]
    have mul := Nat.mul_le_mul_left D (Nat.pow_le_pow_left tC 2)
    have dsmall : 400*D^3≤q := by dsimp [Q] at qge; omega
    have aux := Nat.mul_le_mul_right (q^2) dsmall
    dsimp [A] at mul
    exact le_trans (by nlinarith only [mul,aux] : D*t^2 ≤ q^3) (cube_le_pow qp)
  let h := t-3*q
  have th : 3*q+h=t := Nat.add_sub_of_le (by dsimp [A] at qt; nlinarith [Nat.mul_le_mul_right q dp])
  have hp : 0<h := by dsimp [A] at qt; nlinarith [Nat.mul_le_mul_right q dp]
  have tp : 10≤t := by omega
  have htD : 2*D*t ≤ (2*D+1)*h := by dsimp [A] at qt; nlinarith [congrArg (2*D*·) th]
  have htL : 3*(2*D+1)*h ≤ L := by
    have := Nat.mul_le_mul_left (D*t) tp
    have := Nat.mul_le_mul_left t dp
    nlinarith [Nat.mul_le_mul_left (6*D+3) (show h≤t by omega)]
  have hL : h≤L := by nlinarith
  have dL : 2*(D+1)≤L := by nlinarith [Nat.mul_le_mul_left D (show 4≤t^2 by nlinarith)]
  have sq : L^2≤k := calc
    _ = 2^(q*2) := (pow_mul _ _ _).symm
    _ ≤ 2^(t-1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ k := klo.le
  have lib : 2*L^2*2^h ≤ 2*k := by
    have qh : q*2+h ≤ t-1 := by omega
    have p := Nat.pow_le_pow_right (by decide : 0<2) qh
    dsimp [L]; rw [← pow_mul, Nat.mul_assoc,←pow_add]
    omega
  let G := L/h+1
  let U := k/L+1
  have divs (x y : ℕ) (pos : 0<y) : x ≤ (x/y+1)*y ∧ (x/y+1)*y ≤ x+y := by
    constructor
    · exact ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)).le
    · rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have lk : L ≤ k := (Nat.le_self_pow (by norm_num) L).trans sq
  have dtt : D*t ≤ L := by have := Nat.mul_le_mul_left (D*t) (show 1 ≤ t by omega); nlinarith only [large, this]
  have tk : 100*d*t ≤ k := dtt.trans lk
  have tbig : 10000*d ≤ t := by
    have q10 : 10 ≤ Q := by dsimp [Q]; omega
    exact le_trans (by dsimp [A,D]; omega : 10000*d ≤ A*10) (le_trans (Nat.mul_le_mul_left A q10) ht)
  have t2 : t+3+k/50 ≤ 2^t := by
    have : k ≤ 2^t := khi
    have : 100*t ≤ k := by nlinarith
    omega
  obtain ⟨e,he⟩ : ∃ e, e = k/d := ⟨_,rfl⟩
  have e1 : d*e ≤ k := by rw [he]; exact Nat.mul_div_le k d
  have e2 : k < d*e + d := by rw [he]; have := Nat.div_add_mod k d; have := Nat.mod_lt k (show 0 < d by omega); nlinarith
  have e3 : 16*e ≤ k := le_trans (Nat.mul_le_mul_right e hd) e1
  have hrow : ∀ r, (raw r).length = t+2 := by intro r; simp [raw]
  have hz : ∀ r, (raw r).getD t false = false := by intro r; simp [raw]
  have hs : s*(2*t) ≤ 3*k := Nat.div_mul_le_self _ _
  have d1 : (d-1)*k + k = d*k := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  constructor
  · intro H
    let B := (d+2)*k/(d*t)
    have hB : B*(d*t) ≤ (d+2)*k := Nat.div_mul_le_self _ _
    have dB : 5000*(d*B) ≤ k := by
      have : B*t*d ≤ 2*k*d := by nlinarith only [hB, hd]
      have x1 : B*t ≤ 2*k := Nat.le_of_mul_le_mul_right this (by omega)
      have x2 := Nat.mul_le_mul_left B tbig
      nlinarith only [x1, x2]
    have Bk : B ≤ k/50 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith only [dB, hd]
    let rowh := fun (hh : name) (r : Fin k) => raw r ++ [hh r]
    let Fs := fun (hh : name) (b : ℕ) => (univ : Finset name).filter (fun x => Fits (t+3) (rowh hh) x b)
    have sub : reached H ⊆ H.biUnion (fun hh => (range (B+1)).biUnion (fun v => Fs hh v ×ˢ Fs hh (B - v))) := by
      intro z hz
      simp only [reached, pairs, mem_filter, mem_univ, true_and] at hz
      obtain ⟨_, px, py, hh, hH, u, v, w, huvw, au, xv, yw⟩ := hz
      have cx : price z.1 ≤ u+v := Nat.sInf_le (compose hrow au xv)
      have cy : price z.2 ≤ u+w := Nat.sInf_le (compose hrow au yw)
      have c1 := Nat.mul_le_mul_left (d*t) cx
      have c2 := Nat.mul_le_mul_left (d*t) cy
      have c3 := Nat.mul_le_mul_left (d*t) huvw
      have c4 := Nat.mul_le_mul_left d hs
      have vw : v + w ≤ B := by
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        nlinarith only [c1, c2, c3, c4, px, py, d1]
      exact mem_biUnion.mpr ⟨hh, hH, mem_biUnion.mpr ⟨v, mem_range.mpr (by omega),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, xv⟩, mem_filter.mpr ⟨mem_univ _, Fits.mono yw (by omega)⟩⟩⟩⟩
    apply (card_le_card sub).trans
    apply card_biUnion_le_card_mul
    intro hh _
    have hrh : ∀ r, (rowh hh r).length = t+3 := by intro r; simp [rowh, hrow]
    have hzh : ∀ r, (rowh hh r).getD t false = false := by
      intro r; simp only [rowh]; rw [List.getD_append _ _ _ _ (by rw [hrow]; omega)]; exact hz r
    have each : ∀ v ∈ range (B+1), (Fs hh v ×ˢ Fs hh (B-v)).card ≤ 2^(10*(B+2)+t*(B+4)) := by
      intro v hv
      have hvB : v ≤ B := Nat.lt_succ_iff.mp (mem_range.mp hv)
      rw [card_product]
      have k1 := count_fits (rowh hh) hrh t (by omega) hzh v (Fs hh v) (fun f hf => (mem_filter.mp hf).2)
      have k2 := count_fits (rowh hh) hrh t (by omega) hzh (B-v) (Fs hh (B-v)) (fun f hf => (mem_filter.mp hf).2)
      have p1 := power_count (t+3) v t (by omega)
      have p2 := power_count (t+3) (B-v) t (by omega)
      obtain ⟨w, hw⟩ : ∃ w, B = v + w := ⟨B - v, by omega⟩
      calc _ ≤ _ := Nat.mul_le_mul (k1.trans p1) (k2.trans p2)
        _ = _ := by rw [← pow_add]; congr 1; rw [hw, Nat.add_sub_cancel_left]; ring
    apply (card_biUnion_le_card_mul _ _ _ each).trans
    rw [card_range]
    calc (B+1) * 2^(10*(B+2)+t*(B+4)) ≤ 2^B * 2^(10*(B+2)+t*(B+4)) :=
          Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
      _ = 2^(B+(10*(B+2)+t*(B+4))) := (pow_add _ _ _).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [← he]
        have : t*B*d ≤ (d+2)*k := by nlinarith only [hB]
        have goalD : d*(B+(10*(B+2)+t*(B+4))) ≤ d*(k+3*e) := by nlinarith only [this, dB, e2, tk, hd, tbig]
        exact Nat.le_of_mul_le_mul_left goalD (by omega)
  · let m := k - k/2 - e
    have hm : m = k - k/2 - e := rfl
    have e4 : 2 ≤ e := by nlinarith only [e2, tk, tbig, hd]
    let H : Finset name := univ.filter (fun hh => ∀ a : Fin k, a.val < m → hh a = false)
    refine ⟨H, ?_, ?_⟩
    · have inj : H.card ≤ (univ : Finset (Fin (k-m) → Bool)).card := by
        apply card_le_card_of_injOn (fun hh i => hh ⟨m + i.val, by omega⟩) (by intro _ _; simp)
        intro x hx y hy exy
        simp only [H, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy
        funext a
        by_cases ha : a.val < m
        · rw [hx a ha, hy a ha]
        · have := congrFun exy ⟨a.val - m, by omega⟩
          simpa [show m + (a.val - m) = a.val by omega] using this
      rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at inj
      rw [← he]
      exact inj.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    · let b0 := (d-1)*k/(d*t)
      have hb0 : b0*(d*t) ≤ (d-1)*k := Nat.div_mul_le_self _ _
      have db0 : 5000*(d*b0) ≤ k := by
        have : b0*t*d ≤ k*d := by nlinarith only [hb0, d1]
        have x1 : b0*t ≤ k := Nat.le_of_mul_le_mul_right this (by omega)
        have x2 := Nat.mul_le_mul_left b0 tbig
        nlinarith only [x1, x2]
      have b0k : b0 ≤ k/50 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith only [db0, hd]
      let easy := (univ : Finset name).filter (fun f => Fits (t+2) raw f b0)
      have easyB : easy.card ≤ 2^(k-2) := by
        apply (count_fits raw hrow t (by omega) hz b0 easy (fun f hf => (mem_filter.mp hf).2)).trans
        apply (power_count (t+2) b0 t (by omega)).trans
        apply Nat.pow_le_pow_right (by norm_num)
        have : t*b0*d + k ≤ d*k := by nlinarith only [hb0, d1]
        have k2 : d*(k-2) + 2*d = d*k := by rw [mul_comm 2 d, ← Nat.mul_add]; congr 1; omega
        have goalD : d*(10*(b0+1)+t*(b0+2)) ≤ d*(k-2) := by nlinarith only [this, k2, db0, tk, hd, tbig]
        exact Nat.le_of_mul_le_mul_left goalD (by omega)
      have mk : m ≤ k := by omega
      have cU : m/L < U := Nat.lt_succ_of_le (Nat.div_le_div_right mk)
      have kU : k ≤ U*L := (divs k L pL).1
      have cost := price2 (D:=D) (G:=G) (U:=U) (c:=m/L) (m:=m) rfl hd (by omega) htD htL (divs L h hp).2 hL
        (divs k L pL).2 (Nat.div_mul_le_self m L) cU.le large dL sq lib (by rw [← he]; omega) (by rw [← he]; exact e2)
      have fib := hard_fibers (k:=k) (m:=m) mk (by omega) (by omega) easy easyB (reached H) (by
        intro f g ag ne hf hg
        obtain ⟨fu, fv, fw⟩ := forkBuild (t:=t) (q:=q) (G:=G) (h:=h) (U:=U) (c:=m/L) (m:=m) khi hp
          (divs L h hp).1 rfl cU kU f g ag
        have exp : ∀ x : name, x ∉ easy → ∀ b, alone x b → (d-1)*k ≤ d*t*price x := by
          intro x hx b hb
          have mem := Nat.sInf_mem (s := {b | alone x b}) ⟨b, hb⟩
          have big : b0 < price x := by
            by_contra! le
            exact hx (mem_filter.mpr ⟨mem_univ _, Fits.mono mem le⟩)
          have h1 : (d-1)*k < d*t*(b0+1) := Nat.lt_mul_div_succ ((d-1)*k) (show 0 < d*t by positivity)
          have h2 := Nat.mul_le_mul_left (d*t) (show b0+1 ≤ price x by omega)
          omega
        simp only [reached, pairs, mem_filter, mem_univ, true_and]
        refine ⟨ne, exp f hf _ (compose hrow fu fv), exp g hg _ (compose hrow fu fw), _,
          mem_filter.mpr ⟨mem_univ _, fun a ha => by simp [ha]⟩, _, _, _, ?_, fu, fv, fw⟩
        exact le_trans (le_of_eq (by ring)) cost)
      refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) fib.2
      omega

end PEqualNP.Outside.L_lib_1956_aux.Builders

theorem PEqualNP.Outside.L_lib_1956 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ d : Nat, 16 ≤ d → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
    let name := Fin k → Bool
    let s := 3*k/(2*t)
    let raw := fun r : Fin k => List.ofFn (fun i : Fin t => r.val.testBit i.val) ++ [false,true]
    let legal := fun n (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack n C
    let fits := fun (n : Nat) (row : Fin k → List Bool) (x : name) (b : Nat) =>
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal n C ∧ C.size ≤ b ∧
        ∃ p : Fin (n+C.size), ∀ r, (C.wires (row r)).getD p.val false = x r
    let alone := fits (t+2) raw
    let price := fun x => sInf {b : Nat | alone x b}
    let withPort := fun (h : name) => fits (t+3) (fun r => raw r ++ [h r])
    let fork := fun h x y => ∃ u v w : Nat,
      u+v+w ≤ s ∧ alone h u ∧ withPort h x v ∧ withPort h y w
    let pairs : Finset (name × name) := Finset.univ
    let reached := fun (H : Finset name) => pairs.filter (fun z =>
      z.1 ≠ z.2 ∧ (d-1)*k ≤ d*t*price z.1 ∧ (d-1)*k ≤ d*t*price z.2 ∧
        ∃ h ∈ H, fork h z.1 z.2)
    (∀ H, (reached H).card ≤ H.card * 2^(k+3*(k/d))) ∧
      ∃ H, H.card ≤ 2^(k/2+k/d) ∧ 2^(k+k/2-2*(k/d)) ≤ (reached H).card :=
  PEqualNP.Outside.L_lib_1956_aux.Builders.main
