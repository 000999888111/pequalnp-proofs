import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1657_aux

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
end PEqualNP.Outside.L_lib_1657_aux

namespace PEqualNP.Outside.L_lib_1657_aux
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
end PEqualNP.Outside.L_lib_1657_aux

namespace PEqualNP.Outside.L_lib_1657_aux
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

end PEqualNP.Outside.L_lib_1657_aux

namespace PEqualNP.Outside.L_lib_1657_aux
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

end PEqualNP.Outside.L_lib_1657_aux

namespace PEqualNP.Outside.L_lib_1657_aux

theorem quadratic_le_pow (t : ℕ) (ht : 8 ≤ t) : t*t ≤ 2^(t-1) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have e : t+1-1 = (t-1)+1 := by omega
    rw [e,pow_succ]
    nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ t by omega)]

theorem power_count (n b t : ℕ) (h : n+b ≤ 2^t) :
    17^(2*b+2)*(n+b)^(b+2) ≤ 2^(10*(b+1)+t*(b+2)) := by
  calc
    _ ≤ (2^5)^(2*b+2) * (2^t)^(b+2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left h _)
    _ = _ := by simp only [←pow_mul,←pow_add]; congr 1; omega

theorem threshold (d : ℕ) (hd : 1 ≤ d) : ∃ K : ℕ, ∀ k t : ℕ, K ≤ k →
    2^(t-1) < k → k ≤ 2^t →
    let s := 3*k/(2*t)
    let count := fun b => 17^(2*b+2)*(t+2+b)^(b+2)
    8 ≤ k ∧ count s ^ 2 ≤ 2^(3*k+k/d) ∧ count (s/2) ≤ 2^(k-2) := by
  refine ⟨2^(256*d),?_⟩
  intro k t hK hlow hhigh s count
  have ht : 256*d ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hK.trans hhigh)
  have h8 : 8 ≤ t := by omega
  have hquad := (quadratic_le_pow t h8).trans hlow.le
  have kt : 128*d*(t+1) ≤ k := by
    have aux := Nat.mul_le_mul_right t ht
    nlinarith [Nat.mul_le_mul_right (128*d) (show 1 ≤ t by omega)]
  have hs : s*(2*t) ≤ 3*k := Nat.div_mul_le_self _ _
  have hsmall : 128*d*s ≤ k := by
    have z := Nat.mul_le_mul_left s ht
    nlinarith
  have sl : 4*s ≤ k := by nlinarith [Nat.mul_le_mul_left s hd]
  have scale : t+2+s ≤ 2^t := by
    refine le_trans ?_ hhigh
    nlinarith [Nat.mul_le_mul_right (t+1) hd]
  refine ⟨by nlinarith [Nat.mul_le_mul_right (t+1) hd],?_,?_⟩
  · have hpow := Nat.pow_le_pow_left (power_count (t+2) s t scale) 2
    apply hpow.trans
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have err : (20*(s+1)+4*t)*d ≤ k := by nlinarith
    have frac := (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr err
    nlinarith
  · have half := Nat.div_mul_le_self s 2
    apply (power_count (t+2) (s/2) t (le_trans (by omega) scale)).trans
    apply Nat.pow_le_pow_right (by decide)
    have mult := Nat.mul_le_mul_right t half
    have norm : 10 * (s+1) + 2*t ≤ k/8 := by
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      nlinarith [Nat.mul_le_mul_left s hd,Nat.mul_le_mul_right (t+1) hd]
    nlinarith [Nat.div_mul_le_self k 8, Nat.sub_add_cancel (show 2 ≤ k by nlinarith)]
end PEqualNP.Outside.L_lib_1657_aux

namespace PEqualNP.Outside.L_lib_1657_aux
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
end PEqualNP.Outside.L_lib_1657_aux

namespace PEqualNP.Outside.L_lib_1657_aux

theorem lower_exp (d k : ℕ) (hd : 1 ≤ d) (hk : 32*d ≤ k) :
    let m := (2*d-1)*k/(4*d)
    2 ≤ m ∧ m ≤ k ∧ 3*k ≤ 2*(k+m-2)+k/d := by
  intro m
  have dm : 0 < 4*d := by omega
  have e : 2*d-1+1 = 2*d := by omega
  have em := congrArg (fun v => v*k) e
  have floorLow : m*(4*d) ≤ (2*d-1)*k := Nat.div_mul_le_self ..
  have floorHigh : (2*d-1)*k < (m+1)*(4*d) := (Nat.div_lt_iff_lt_mul dm).mp (Nat.lt_succ_self m)
  have fd := Nat.div_add_mod k d
  have rem := Nat.mod_lt k (by omega : 0<d)
  have mk : m ≤ k := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right (4*d) (show k+1 ≤ m by omega)]
  have m2 : 2 ≤ m := by
    by_contra! h
    have h1 : m+1 ≤ 2 := by omega
    have ht : 1 ≤ 2*d-1 := by omega
    nlinarith [Nat.mul_le_mul_right k ht, Nat.mul_le_mul_right (4*d) h1]
  refine ⟨m2,mk,?_⟩
  have sub : k+m-2+2=k+m := by omega
  by_contra! h
  have z := Nat.mul_le_mul_right (2*d) (show 2*(k+m-2)+k/d+1 ≤ 3*k by omega)
  nlinarith [congrArg (fun v => v*(2*d)) sub]
end PEqualNP.Outside.L_lib_1657_aux

namespace PEqualNP.Outside.L_lib_1657_aux
open PEqualNP.CircuitLowerBounds
open Finset

def rawBits {k t : ℕ} (a : Fin k) := List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]
def bitEnv {k t : ℕ} (a : Fin k) (i : Fin (t+2)) := (rawBits (t:=t) a).getD i.val false

theorem bitEnv_false {k t : ℕ} (a : Fin k) :
    bitEnv (t:=t) a ⟨t,by omega⟩ = false := by simp [bitEnv,rawBits]

theorem bitEnv_raw {k t : ℕ} (a : Fin k) : List.ofFn (bitEnv (t:=t) a) = rawBits (t:=t) a := by
  unfold bitEnv
  rw [ofFn_getD_pad _ _ _ (by simp [rawBits])]
  simp [rawBits]

def fitsAt {k : ℕ} (t b : ℕ) (f : Table k) := ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧ C.size ≤ b ∧
  ∃ i : Fin (t+2+C.size), (fun x => (C.wires (rawBits (t:=t) x)).getD i.val false) = f

def joinAt {k : ℕ} (t b : ℕ) (f g : Table k) := ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧ C.size ≤ b ∧
  ∃ i j : Fin (t+2+C.size), (fun x => (C.wires (rawBits (t:=t) x)).getD i.val false) = f ∧
    (fun x => (C.wires (rawBits (t:=t) x)).getD j.val false) = g

theorem join_count (k t b : ℕ) :
    letI := Classical.propDecidable
    (univ.filter (fun z : Table k × Table k => joinAt t b z.1 z.2)).card ≤
      17^(2*b+2)*(t+2+b)^(b+2) := by
  classical
  apply count_pairs bitEnv ⟨t,by omega⟩ bitEnv_false
  intro z hz
  obtain ⟨C,hc,_,hb,i,j,hi,hj⟩ := (mem_filter.mp hz).2
  exact ⟨C,hc,hb,i.val,j.val,by simpa only [bitEnv_raw] using hi,by simpa only [bitEnv_raw] using hj⟩

theorem fits_count (k t b : ℕ) :
    letI := Classical.propDecidable
    (univ.filter (fitsAt (k:=k) t b)).card ≤ 17^(2*b+2)*(t+2+b)^(b+2) := by
  classical
  let U := univ.filter (fitsAt (k:=k) t b)
  let F (f : Table k) := (f,f)
  have inj : Function.Injective F := fun x y h => congrArg Prod.fst h
  have p := count_pairs bitEnv ⟨t,by omega⟩ bitEnv_false b (U.image F) (by
    intro z hz
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    obtain ⟨C,hc,_,hb,i,hi⟩ := (mem_filter.mp hf).2
    exact ⟨C,hc,hb,i.val,i.val,by simpa only [bitEnv_raw,F] using hi,by simpa only [bitEnv_raw,F] using hi⟩)
  rw [card_image_of_injective _ inj] at p
  convert p using 2
  ext f
  simp [U]

def Synthesis := ∀ d : ℕ, 1 ≤ d → ∃ K : ℕ, ∀ k t : ℕ, K ≤ k → 2^(t-1)<k → k≤2^t →
  ∀ f g : Table k, Agree ((2*d-1)*k/(4*d)) f g → joinAt t (3*k/(2*t)) f g

set_option maxHeartbeats 1000000 in
theorem remaining (syn : Synthesis) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d : Nat, 1 ≤ d → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let s := 3*k/(2*t)
  let M := (2*d-1)*k/(4*d)
  let raw := fun a : Fin k => List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]
  let legal := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C
  let atWire := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (i : Fin (t+2+C.size))
      (a : Fin k) => (C.wires (raw a)).getD i.val false
  let fits := fun (f : Fin k → Bool) (b : Nat) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.size ≤ b ∧ ∃ i, atWire C i = f
  let joined := fun (f g : Fin k → Bool) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.size ≤ s ∧
      ∃ i j, atWire C i = f ∧ atWire C j = g
  let pairs : Finset ((Fin k → Bool) × (Fin k → Bool)) := Finset.univ
  let E := pairs.filter (fun z => joined z.1 z.2)
  let D := E.filter (fun z => z.1 ≠ z.2 ∧ ¬ fits z.1 (s/2) ∧ ¬ fits z.2 (s/2))
  (∀ f g, (∀ a : Fin k, M ≤ a.val → f a = g a) → joined f g) ∧
  (∃ h : Fin k → Bool, 2^(M-1) ≤
    ((Finset.univ : Finset (Fin k → Bool)).filter (fun f =>
      (∀ a : Fin k, M ≤ a.val → f a = h a) ∧ ¬ fits f (s/2))).card) ∧
  2^(3*k) ≤ D.card^2 * 2^(k/d) ∧ E.card^2 ≤ 2^(3*k+k/d)) := by
  classical
  intro d hd
  obtain ⟨K1,h1⟩ := syn d hd
  obtain ⟨K2,h2⟩ := threshold d hd
  refine ⟨max (32*d) (max K1 K2),?_⟩
  intro k t hK hlo hhi s m raw legal atWire fits joined pairs E D
  have big := (le_max_left (32*d) (max K1 K2)).trans hK
  have k1 := (le_max_left K1 K2).trans ((le_max_right (32*d) (max K1 K2)).trans hK)
  have k2 := (le_max_right K1 K2).trans ((le_max_right (32*d) (max K1 K2)).trans hK)
  have hs := h1 k t k1 hlo hhi
  obtain ⟨hk,up,down⟩ := h2 k t k2 hlo hhi
  obtain ⟨hm,mk,exponent⟩ := lower_exp d k hd big
  change 2 ≤ m at hm
  change m ≤ k at mk
  change 3*k ≤ 2*(k+m-2)+k/d at exponent
  have jf (f g : Table k) : joined f g ↔ joinAt t s f g := by
    simp only [joined,legal,atWire,joinAt,raw,rawBits,and_assoc]
  have ff (f : Table k) (b : ℕ) : fits f b ↔ fitsAt t b f := by
    simp only [fits,legal,atWire,fitsAt,raw,rawBits,and_assoc]
  have join (f g : Table k) (ag : Agree m f g) : joined f g := (jf f g).mpr (hs f g ag)
  let easy := Finset.univ.filter (fitsAt (k:=k) t (s/2))
  have easyBound : easy.card ≤ 2^(k-2) := by
    apply le_trans _ down
    convert fits_count k t (s/2) using 2
    ext f
    simp [easy]
  have fiber := hard_fibers mk (by omega) hm easy easyBound D (by
    intro f g ag ne hf hg
    simp only [D,E,pairs,mem_filter,mem_univ,true_and]
    exact ⟨join f g ag,ne,
      fun he => hf (mem_filter.mpr ⟨mem_univ _,(ff _ _).mp he⟩),
      fun he => hg (mem_filter.mpr ⟨mem_univ _,(ff _ _).mp he⟩)⟩)
  refine ⟨join,?_,?_,?_⟩
  · obtain ⟨h,hcard⟩ := fiber.1
    refine ⟨h,?_⟩
    apply hcard.trans
    apply card_le_card
    intro f hf
    simp only [mem_filter,mem_univ,true_and] at hf ⊢
    exact ⟨hf.1,fun he => hf.2 (mem_filter.mpr ⟨mem_univ _,(ff _ _).mp he⟩)⟩
  · have z := Nat.pow_le_pow_right (by decide : 0<2) exponent
    rw [pow_add,Nat.mul_comm 2 (k+m-2)] at z
    exact z.trans (Nat.mul_le_mul_right _ (by simpa only [pow_mul] using Nat.pow_le_pow_left fiber.2 2))
  · apply le_trans _ up
    apply Nat.pow_le_pow_left _ 2
    apply le_trans _ (join_count k t s)
    apply card_le_card
    intro z hz
    simp only [E,pairs,mem_filter,mem_univ,true_and] at hz ⊢
    exact (jf _ _).mp hz
end PEqualNP.Outside.L_lib_1657_aux

namespace PEqualNP.Outside.L_lib_1657_aux.Builders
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
end PEqualNP.Outside.L_lib_1657_aux.Builders

namespace PEqualNP.Outside.L_lib_1657_aux.Builders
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
end PEqualNP.Outside.L_lib_1657_aux.Builders

namespace PEqualNP.Outside.L_lib_1657_aux.Builders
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
end PEqualNP.Outside.L_lib_1657_aux.Builders

namespace PEqualNP.Outside.L_lib_1657_aux.Builders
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
end PEqualNP.Outside.L_lib_1657_aux.Builders

namespace PEqualNP.Outside.L_lib_1657_aux.Builders
open scoped Classical
noncomputable section

def costBound (t G h U V : ℕ) := t+G*h*t+U*t+G*2^h*h+U*(G+2)+V*(G+2)+4

theorem finiteJoin {t k q G h U V m : ℕ} (lower : k≤2^t) (hh : 0<h)
    (cover : 2^q ≤ G*h) (uBound : k≤U*2^q) (vBound : m≤V*2^q) (vu : V≤U)
    (f g : Table k) (agree : Agree m f g) : joinAt t (costBound t G h U V) f g := by
  let L := 2^q
  have hl : 0<L := by dsimp [L]; positivity
  let delta : Col k := fun a => xor (f a) (g a)
  have fs : ∀ a : Fin k, U ≤ a.val/L → f a=false := by
    intro a e
    have e' := (Nat.le_div_iff_mul_le hl).mp e
    exact False.elim (a.isLt.not_ge (uBound.trans e'))
  have ds : ∀ a : Fin k, V ≤ a.val/L → delta a=false := by
    intro a e
    have e' := (Nat.le_div_iff_mul_le hl).mp e
    have same := agree a (vBound.trans e')
    simp [delta,same]
  obtain ⟨tr,S,hs,baseS,atoms,tops⟩ := selectors t k q G h U lower
  have z : (fun _ => false) ∈ S := baseS (Or.inl rfl)
  obtain ⟨T,ht,st,lib⟩ := maskLibrary G h (atomAt L) hs z atoms
  obtain ⟨A,ha,ta,fa⟩ := compileRows (atomAt L) (topAt L) (patternAt L f) U ht (st z)
    (fun i hi => st (tops i hi)) lib
  rw [coverValue hl hh cover f fs] at fa
  obtain ⟨B,hb,ab,db⟩ := compileRows (atomAt L) (topAt L) (patternAt L delta) V ha (ta (st z))
    (fun i hi => ta (st (tops i (hi.trans_le vu)))) (fun i p => ta (lib i p))
  rw [coverValue hl hh cover delta ds] at db
  obtain ⟨C,_,hc,bc,tap⟩ := addXor hb (ab fa) db
  have eqg : (fun a => xor (f a) (delta a)) = g := by
    funext a; cases e : f a <;> cases e' : g a <;> simp [delta,e,e']
  rw [eqg] at tap
  obtain ⟨gs,legal,back,size,_,mem⟩ := hc
  obtain ⟨i,ib,fi⟩ := mem f (bc (ab fa))
  obtain ⟨j,jb,gj⟩ := mem g tap
  have eqRaw (a : Fin k) : raw (inputMask t k) a = rawBits (t:=t) a := by
    simp [raw,inputMask,rawBits]
  exact ⟨⟨gs,0⟩,legal,back,size,⟨i,ib⟩,⟨j,jb⟩,by funext a; simpa only [val,eqRaw] using congrFun fi a,
    by funext a; simpa only [val,eqRaw] using congrFun gj a⟩

end
end PEqualNP.Outside.L_lib_1657_aux.Builders

namespace PEqualNP.Outside.L_lib_1657_aux.Builders

theorem price {d D t G h U V m k L : ℕ} (Ddef : D=100*d) (dpos : 1≤d) (tp : 1≤t)
    (h1 : 2*D*t ≤ (2*D+1)*h) (h2 : 3*(2*D+1)*h ≤ L) (gcap : G*h ≤ L+h)
    (hL : h≤L) (row : (U+V)*L ≤ k+m+2*L) (uCap : U*L ≤ 2*k)
    (large : D*t^2 ≤ L) (dL : 2*(D+1)≤L) (sq : L^2 ≤ k)
    (lib : 2*L^2*2^h ≤ 2*k) (mcap : 4*d*m ≤ (2*d-1)*k) :
    costBound t G h U V ≤ 3*k/(2*t) := by
  have first : 2*D*t*(G+2) ≤ (2*D+1)*(L+3*h) := calc
    _ ≤ ((2*D+1)*h)*(G+2) := Nat.mul_le_mul_right _ h1
    _ = (2*D+1)*(G*h+2*h) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have rt : D*t*(G+2) ≤ (D+1)*L := by nlinarith only [first,h2]
  have r := Nat.mul_le_mul_right (U+V) rt
  have r' := Nat.mul_le_mul_left (D+1) row
  have rowcost : D*t*(U*(G+2)+V*(G+2)) ≤ (D+1)*(k+m+2*L) := by nlinarith only [r,r']
  have addRow := Nat.mul_le_mul_right L dL
  have lk : L≤k := by nlinarith [Nat.le_self_pow (by decide : 2≠0) L]
  have m' : m≤k := by
    have a : 2*d-1 ≤ 4*d := by omega
    have b := Nat.mul_le_mul_right k a
    exact Nat.le_of_mul_le_mul_left (mcap.trans b) (by omega)
  have dtt : D*t≤L := by
    have e := Nat.mul_le_mul_left (D*t) tp
    nlinarith only [large,e]
  have b1 := Nat.mul_le_mul large (show G*h ≤ 2*L by omega)
  have b2 := Nat.mul_le_mul_right U large
  have b3 := Nat.mul_le_mul dtt (show G*h≤2*L by omega)
  have b4 := Nat.mul_le_mul_right (2^h) b3
  have budget : D*t*costBound t G h U V ≤ (D+1)*(k+m)+13*k := by
    unfold costBound
    nlinarith only [rowcost,b1,b2,uCap,b4,lib,sq,large,dtt,lk,addRow]
  apply (Nat.le_div_iff_mul_le (by omega : 0<2*t)).mpr
  have sub : 2*d-1+1=2*d := by omega
  have e := congrArg (·*k) sub
  subst D
  have goal' : d*(costBound t G h U V*(2*t))≤d*(3*k) := by
    nlinarith only [mcap,e,budget,m']
  exact Nat.le_of_mul_le_mul_left goal' (by omega)
end PEqualNP.Outside.L_lib_1657_aux.Builders

namespace PEqualNP.Outside.L_lib_1657_aux.Builders

theorem cube_le_pow {q : ℕ} (hq : 10≤q) : q^3 ≤ 2^q := by
  induction q,hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ (2:ℕ)]
    nlinarith [Nat.mul_le_mul_left (q*q) hq,Nat.mul_le_mul_left q hq]

theorem parameterized : Synthesis := by
  intro d hd
  let D := 100*d
  let A := 10*D
  let Q := 1000*D^3+10
  refine ⟨2^(A*Q),?_⟩
  intro k t hK klo khi f g agree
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
  let m := (2*d-1)*k/(4*d)
  let V := m/L+1
  have divs (x y : ℕ) (pos : 0<y) : x ≤ (x/y+1)*y ∧ (x/y+1)*y ≤ x+y := by
    constructor
    · exact ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)).le
    · rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have mcap : 4*d*m ≤ (2*d-1)*k := by simpa [m,Nat.mul_comm] using Nat.div_mul_le_self ((2*d-1)*k) (4*d)
  have mk : m≤k := by
    exact Nat.le_of_mul_le_mul_left (mcap.trans (Nat.mul_le_mul_right _ (show 2*d-1≤4*d by omega))) (by omega)
  obtain ⟨C,hC,hB,size,rest⟩ := finiteJoin khi hp (divs L h hp).1 (divs k L pL).1
    (divs m L pL).1 (Nat.add_le_add_right (Nat.div_le_div_right mk) 1) f g agree
  refine ⟨C,hC,hB,size.trans (price (D:=D) rfl hd (by omega) htD htL (divs L h hp).2 hL ?_ ?_
    large dL sq lib mcap),rest⟩
  · rw [Nat.add_mul]; exact le_trans (Nat.add_le_add (divs k L pL).2 (divs m L pL).2) (by omega)
  · have : L≤k := by nlinarith [Nat.le_self_pow (by decide : 2≠0) L]
    exact (divs k L pL).2.trans (by omega)
end PEqualNP.Outside.L_lib_1657_aux.Builders

theorem PEqualNP.Outside.L_lib_1657 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d : Nat, 1 ≤ d → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let s := 3*k/(2*t)
  let M := (2*d-1)*k/(4*d)
  let raw := fun a : Fin k => List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]
  let legal := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C
  let atWire := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (i : Fin (t+2+C.size))
      (a : Fin k) => (C.wires (raw a)).getD i.val false
  let fits := fun (f : Fin k → Bool) (b : Nat) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.size ≤ b ∧ ∃ i, atWire C i = f
  let joined := fun (f g : Fin k → Bool) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.size ≤ s ∧
      ∃ i j, atWire C i = f ∧ atWire C j = g
  let pairs : Finset ((Fin k → Bool) × (Fin k → Bool)) := Finset.univ
  let E := pairs.filter (fun z => joined z.1 z.2)
  let D := E.filter (fun z => z.1 ≠ z.2 ∧ ¬ fits z.1 (s/2) ∧ ¬ fits z.2 (s/2))
  (∀ f g, (∀ a : Fin k, M ≤ a.val → f a = g a) → joined f g) ∧
  (∃ h : Fin k → Bool, 2^(M-1) ≤
    ((Finset.univ : Finset (Fin k → Bool)).filter (fun f =>
      (∀ a : Fin k, M ≤ a.val → f a = h a) ∧ ¬ fits f (s/2))).card) ∧
  2^(3*k) ≤ D.card^2 * 2^(k/d) ∧ E.card^2 ≤ 2^(3*k+k/d)) := by
  exact PEqualNP.Outside.L_lib_1657_aux.remaining PEqualNP.Outside.L_lib_1657_aux.Builders.parameterized
