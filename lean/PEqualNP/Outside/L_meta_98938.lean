import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98938_aux

open PEqualNP.CircuitLowerBounds PEqualNP.ReadOnceFormula

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma foldl_step_len (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, step, List.length_append, List.length_cons, List.length_nil]
    omega

lemma getD_append_left_lt (w t : List Bool) (i : ℕ) (hi : i < w.length) :
    (w ++ t).getD i false = w.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_self (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (le_refl w.length)]
  simp

lemma foldl_step_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons]
    have hlt : i < (step w g).length := by
      simp only [step, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [ih (step w g) hlt]
    exact getD_append_left_lt w _ i hi

lemma step_getD_self (w : List Bool) (g : Gate) :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) :=
  getD_append_self w _

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl step x := rfl

lemma ofFn_getD {n : ℕ} (y : Fin n → Bool) (i : Fin n) :
    (List.ofFn y).getD i.val false = y i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.getD_some]

variable {n : ℕ}

def opG : Op → GateOp
  | Op.and => GateOp.and
  | Op.or => GateOp.or

def opB : Op → Bool → Bool → Bool
  | Op.and, a, b => a && b
  | Op.or, a, b => a || b

lemma eval_node (o : Op) (l r : Formula n) (y : Fin n → Bool) :
    (Formula.node o l r).eval y = opB o (l.eval y) (r.eval y) := by
  cases o <;> rfl

def comp : Formula n → ℕ → List Gate × ℕ
  | Formula.leaf i, _ => ([], i.val)
  | Formula.node o l r, b =>
      let L := comp l b
      let R := comp r (b + L.1.length)
      (L.1 ++ R.1 ++ [⟨opG o, [L.2, R.2]⟩], b + L.1.length + R.1.length)

def sides : Formula n → Fin n → List (Op × Formula n)
  | Formula.leaf _, _ => []
  | Formula.node o l r, x =>
      if x ∈ l.leaves then sides l x ++ [(o, r)]
      else if x ∈ r.leaves then sides r x ++ [(o, l)]
      else []

def mergeAux : Op × Formula n → List (Op × Formula n) → List (Op × Formula n)
  | cur, [] => [cur]
  | cur, b :: t =>
      if cur.1 = b.1 then mergeAux (cur.1, Formula.node cur.1 cur.2 b.2) t
      else cur :: mergeAux b t

def mergeS : List (Op × Formula n) → List (Op × Formula n)
  | [] => []
  | a :: t => mergeAux a t

def lv (φ : Formula n) (x : Fin n) : List (Op × Formula n) := mergeS (sides φ x)

def chainEval (y : Fin n → Bool) (L : List (Op × Formula n)) (c : Bool) : Bool :=
  L.foldl (fun acc q => opB q.1 (q.2.eval y) acc) c

def rv (w : List Bool) : Option ℕ → Bool
  | none => false
  | some a => w.getD a false

def pv (w : List Bool) : Option ℕ → Bool
  | none => true
  | some q => w.getD q false

def stepL (b : ℕ) (r p : Option ℕ) (o : Op) (s : Formula n) :
    List Gate × Option ℕ × Option ℕ :=
  match o, r, p with
  | Op.or, none, p => ((comp s b).1, some (comp s b).2, p)
  | Op.or, some a, p =>
      ((comp s b).1 ++ [⟨GateOp.or, [(comp s b).2, a]⟩], some (b + (comp s b).1.length), p)
  | Op.and, none, none => ((comp s b).1, none, some (comp s b).2)
  | Op.and, none, some q =>
      ((comp s b).1 ++ [⟨GateOp.and, [(comp s b).2, q]⟩], none,
        some (b + (comp s b).1.length))
  | Op.and, some a, none =>
      ((comp s b).1 ++ [⟨GateOp.and, [(comp s b).2, a]⟩], some (b + (comp s b).1.length),
        some (comp s b).2)
  | Op.and, some a, some q =>
      ((comp s b).1 ++ [⟨GateOp.and, [(comp s b).2, a]⟩, ⟨GateOp.and, [(comp s b).2, q]⟩],
        some (b + (comp s b).1.length), some (b + (comp s b).1.length + 1))

def proc : List (Op × Formula n) → ℕ → Option ℕ → Option ℕ → List Gate × Option ℕ × Option ℕ
  | [], _, r, p => ([], r, p)
  | (o, s) :: t, b, r, p =>
      let st := stepL b r p o s
      let rest := proc t (b + st.1.length) st.2.1 st.2.2
      (st.1 ++ rest.1, rest.2)

def fin (x b : ℕ) : Option ℕ → Option ℕ → List Gate × ℕ
  | none, none => ([], x)
  | none, some q => ([⟨GateOp.and, [x, q]⟩], b)
  | some a, none => ([⟨GateOp.or, [a, x]⟩], b)
  | some a, some q => ([⟨GateOp.and, [x, q]⟩, ⟨GateOp.or, [a, b]⟩], b + 1)

def circ (φ : Formula n) (x : Fin n) : Circuit :=
  let P := proc (lv φ x) n none none
  let F := fin x.val (n + P.1.length) P.2.1 P.2.2
  ⟨P.1 ++ F.1, F.2⟩

def tap (φ : Formula n) (x : Fin n) : ℕ := (proc (lv φ x) n none none).2.1.getD 0

def tot : List Op → Bool → Bool → ℕ
  | [], hr, hp => hr.toNat + hp.toNat
  | Op.or :: t, hr, hp => hr.toNat + tot t true hp
  | Op.and :: t, hr, hp => hr.toNat + hp.toNat + tot t hr true

lemma comp_len (s : Formula n) (b : ℕ) : (comp s b).1.length + 1 = s.leaves.length := by
  induction s generalizing b with
  | leaf i => simp [comp, Formula.leaves]
  | node o l r ihl ihr =>
    have h1 := ihl b
    have h2 := ihr (b + (comp l b).1.length)
    simp only [comp, Formula.leaves, List.length_append, List.length_cons, List.length_nil]
    omega

lemma comp_out_lt (s : Formula n) (b : ℕ) (hb : n ≤ b) :
    (comp s b).2 < b + (comp s b).1.length := by
  cases s with
  | leaf i => simp only [comp, List.length_nil, Nat.add_zero]; omega
  | node o l r => simp only [comp, List.length_append, List.length_cons, List.length_nil]; omega

lemma comp_out_mem (s : Formula n) (b : ℕ) :
    (∃ i ∈ s.leaves, (comp s b).2 = i.val) ∨ b ≤ (comp s b).2 := by
  cases s with
  | leaf i => left; exact ⟨i, by simp [Formula.leaves], rfl⟩
  | node o l r => right; simp only [comp]; omega

lemma comp_gates (s : Formula n) (b : ℕ) :
    ∀ g ∈ (comp s b).1, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 ∧
      ∀ i ∈ g.inputs, (∃ j ∈ s.leaves, i = j.val) ∨ b ≤ i := by
  induction s generalizing b with
  | leaf i => simp [comp]
  | node o l r ihl ihr =>
    intro g hg
    simp only [comp, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨h1, h2, h3⟩ := ihl b g hg
      refine ⟨h1, h2, fun i hi => ?_⟩
      rcases h3 i hi with ⟨j, hj, rfl⟩ | h
      · exact Or.inl ⟨j, by simp [Formula.leaves, hj], rfl⟩
      · exact Or.inr h
    · obtain ⟨h1, h2, h3⟩ := ihr _ g hg
      refine ⟨h1, h2, fun i hi => ?_⟩
      rcases h3 i hi with ⟨j, hj, rfl⟩ | h
      · exact Or.inl ⟨j, by simp [Formula.leaves, hj], rfl⟩
      · exact Or.inr (by omega)
    · subst hg
      refine ⟨by cases o <;> simp [opG], by simp, fun i hi => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · rcases comp_out_mem l b with ⟨j, hj, h⟩ | h
        · exact Or.inl ⟨j, by simp [Formula.leaves, hj], h⟩
        · exact Or.inr h
      · rcases comp_out_mem r (b + (comp l b).1.length) with ⟨j, hj, h⟩ | h
        · exact Or.inl ⟨j, by simp [Formula.leaves, hj], h⟩
        · exact Or.inr (by omega)

lemma comp_sem (s : Formula n) (b : ℕ) (w : List Bool) (hw : w.length = b) (hb : n ≤ b) :
    ((comp s b).1.foldl step w).getD (comp s b).2 false =
      s.eval (fun i => w.getD i.val false) := by
  induction s generalizing b w with
  | leaf i => rfl
  | node o l r ihl ihr =>
    set A := comp l b with hA
    set B := comp r (b + A.1.length) with hB
    have hwA : (A.1.foldl step w).length = b + A.1.length := by rw [foldl_step_len, hw]
    have hwB : (B.1.foldl step (A.1.foldl step w)).length = b + A.1.length + B.1.length := by
      rw [foldl_step_len, hwA]
    have hoA : A.2 < b + A.1.length := comp_out_lt l b hb
    have hoB : B.2 < b + A.1.length + B.1.length := comp_out_lt r (b + A.1.length) (by omega)
    have hl : (A.1.foldl step w).getD A.2 false = l.eval (fun i => w.getD i.val false) :=
      ihl b w hw hb
    have hr : (B.1.foldl step (A.1.foldl step w)).getD B.2 false =
        r.eval (fun i => (A.1.foldl step w).getD i.val false) :=
      ihr (b + A.1.length) (A.1.foldl step w) hwA (by omega)
    have hyA : (fun i : Fin n => (A.1.foldl step w).getD i.val false) =
        (fun i : Fin n => w.getD i.val false) := by
      funext i
      exact foldl_step_getD_lt _ _ _ (by have := i.isLt; omega)
    rw [hyA] at hr
    have hA2 : (B.1.foldl step (A.1.foldl step w)).getD A.2 false =
        (A.1.foldl step w).getD A.2 false := foldl_step_getD_lt _ _ _ (by omega)
    show ((A.1 ++ B.1 ++ [(⟨opG o, [A.2, B.2]⟩ : Gate)]).foldl step w).getD
      (b + A.1.length + B.1.length) false = _
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hwB,
      step_getD_self, eval_node, ← hl, ← hr]
    simp only [List.map_cons, List.map_nil]
    rw [hA2]
    cases o <;> simp [opG, opB, GateOp.eval]

lemma sides_fst (φ : Formula n) (x : Fin n) : (sides φ x).map Prod.fst = φ.path x := by
  induction φ with
  | leaf i => rfl
  | node o l r ihl ihr =>
    simp only [sides, Formula.path]
    split_ifs <;> simp [ihl, ihr]

lemma sides_perm (φ : Formula n) (x : Fin n) (hx : x ∈ φ.leaves) :
    φ.leaves.Perm (x :: (sides φ x).flatMap (fun q => q.2.leaves)) := by
  induction φ with
  | leaf i =>
    simp only [Formula.leaves, List.mem_singleton] at hx
    subst hx; simp [sides, Formula.leaves]
  | node o l r ihl ihr =>
    simp only [sides, Formula.leaves]
    split_ifs with h1 h2
    · have := (ihl h1).append_right r.leaves
      simpa [List.flatMap_append] using this
    · have := (ihr h2).append_left l.leaves
      refine this.trans ?_
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact List.perm_middle.trans (List.Perm.cons _ List.perm_append_comm)
    · simp [Formula.leaves, h1, h2] at hx

lemma sides_chain (φ : Formula n) (x : Fin n) (hx : x ∈ φ.leaves) (y : Fin n → Bool) :
    φ.eval y = chainEval y (sides φ x) (y x) := by
  induction φ with
  | leaf i =>
    simp only [Formula.leaves, List.mem_singleton] at hx
    subst hx; rfl
  | node o l r ihl ihr =>
    simp only [sides]
    split_ifs with h1 h2
    · rw [eval_node, ihl h1]
      simp only [chainEval, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases o <;> simp [opB, Bool.and_comm, Bool.or_comm]
    · rw [eval_node, ihr h2]
      simp only [chainEval, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · simp [Formula.leaves, h1, h2] at hx

lemma mergeS_fst (L : List (Op × Formula n)) :
    (mergeS L).map Prod.fst = merge (L.map Prod.fst) := by
  have key : ∀ (cur : Op × Formula n) (t : List (Op × Formula n)),
      (mergeAux cur t).map Prod.fst = merge (cur.1 :: t.map Prod.fst) := by
    intro cur t
    induction t generalizing cur with
    | nil => rfl
    | cons q t ih =>
      simp only [mergeAux, List.map_cons, merge]
      split_ifs with h
      · rw [ih]; simp [h]
      · simp [ih]
  cases L with
  | nil => rfl
  | cons a t => exact key a t

lemma mergeS_flat (L : List (Op × Formula n)) :
    (mergeS L).flatMap (fun q => q.2.leaves) = L.flatMap (fun q => q.2.leaves) := by
  have key : ∀ (cur : Op × Formula n) (t : List (Op × Formula n)),
      (mergeAux cur t).flatMap (fun q => q.2.leaves) = (cur :: t).flatMap (fun q => q.2.leaves) := by
    intro cur t
    induction t generalizing cur with
    | nil => rfl
    | cons q t ih =>
      simp only [mergeAux]
      split_ifs with h
      · rw [ih]; simp [Formula.leaves]
      · simp [ih]
  cases L with
  | nil => rfl
  | cons a t => exact key a t

lemma mergeS_chain (y : Fin n → Bool) (L : List (Op × Formula n)) (c : Bool) :
    chainEval y (mergeS L) c = chainEval y L c := by
  have key : ∀ (cur : Op × Formula n) (t : List (Op × Formula n)) (c : Bool),
      chainEval y (mergeAux cur t) c = chainEval y (cur :: t) c := by
    intro cur t
    induction t generalizing cur with
    | nil => intro c; rfl
    | cons q t ih =>
      intro c
      simp only [mergeAux]
      split_ifs with h
      · rw [ih]
        simp only [chainEval, List.foldl_cons, eval_node]
        congr 1
        obtain ⟨o, a⟩ := cur
        obtain ⟨o', b'⟩ := q
        simp only at h ⊢
        subst h
        cases o <;> cases (a.eval y) <;> cases (b'.eval y) <;> cases c <;> rfl
      · simp only [chainEval, List.foldl_cons] at ih ⊢
        rw [ih]
  cases L with
  | nil => rfl
  | cons a t => exact key a t c

lemma eval_update_of_not_mem (s : Formula n) (y : Fin n → Bool) (x : Fin n) (c : Bool)
    (hx : x ∉ s.leaves) : s.eval (Function.update y x c) = s.eval y := by
  induction s with
  | leaf i =>
    simp only [Formula.leaves, List.mem_singleton] at hx
    simp only [Formula.eval]
    exact Function.update_of_ne (Ne.symm hx) _ _
  | node o l r ihl ihr =>
    simp only [Formula.leaves, List.mem_append, not_or] at hx
    rw [eval_node, eval_node, ihl hx.1, ihr hx.2]

lemma chain_update (L : List (Op × Formula n)) (y : Fin n → Bool) (x : Fin n) (c b : Bool)
    (hL : ∀ q ∈ L, x ∉ q.2.leaves) :
    chainEval (Function.update y x c) L b = chainEval y L b := by
  induction L generalizing b with
  | nil => rfl
  | cons q t ih =>
    simp only [chainEval, List.foldl_cons] at ih ⊢
    rw [eval_update_of_not_mem q.2 y x c (hL q (by simp))]
    exact ih _ (fun q' hq' => hL q' (by simp [hq']))

lemma leaves_length_of_readOnce (φ : Formula n) (h : ReadOnce φ) : φ.leaves.length = n := by
  have h1 := Multiset.sum_count_eq_card (s := (Finset.univ : Finset (Fin n)))
    (m := (φ.leaves : Multiset (Fin n))) (fun a _ => Finset.mem_univ a)
  simp only [Multiset.coe_count, Multiset.coe_card] at h1
  rw [← h1]
  have h' : ∀ i : Fin n, List.count i φ.leaves = 1 := h
  simp [h']

lemma mem_leaves_of_readOnce (φ : Formula n) (h : ReadOnce φ) (x : Fin n) : x ∈ φ.leaves := by
  have hx := h x
  exact List.count_pos_iff.mp (by omega)

lemma lv_fst (φ : Formula n) (x : Fin n) : (lv φ x).map Prod.fst = levels φ x := by
  rw [lv, mergeS_fst, sides_fst]
  rfl

lemma lv_chain (φ : Formula n) (x : Fin n) (hx : x ∈ φ.leaves) (y : Fin n → Bool) :
    φ.eval y = chainEval y (lv φ x) (y x) := by
  rw [lv, mergeS_chain]
  exact sides_chain φ x hx y

lemma lv_perm (φ : Formula n) (x : Fin n) (hx : x ∈ φ.leaves) :
    φ.leaves.Perm (x :: (lv φ x).flatMap (fun q => q.2.leaves)) := by
  rw [lv, mergeS_flat]
  exact sides_perm φ x hx

lemma lv_not_mem (φ : Formula n) (x : Fin n) (h : ReadOnce φ) :
    ∀ q ∈ lv φ x, x ∉ q.2.leaves := by
  intro q hq hxq
  have hp := (lv_perm φ x (mem_leaves_of_readOnce φ h x)).count_eq x
  have h1 : φ.leaves.count x = 1 := h x
  rw [h1, List.count_cons_self] at hp
  have h0 : ((lv φ x).flatMap (fun q => q.2.leaves)).count x = 0 := by omega
  rw [List.count_eq_zero] at h0
  exact h0 (List.mem_flatMap.mpr ⟨q, hq, hxq⟩)

lemma lv_sum (φ : Formula n) (x : Fin n) (h : ReadOnce φ) :
    ((lv φ x).map (fun q => q.2.leaves.length)).sum + 1 = n := by
  have hp := (lv_perm φ x (mem_leaves_of_readOnce φ h x)).length_eq
  rw [leaves_length_of_readOnce φ h, List.length_cons, List.length_flatMap] at hp
  omega

lemma stepL_valid (b : ℕ) (r p : Option ℕ) (o : Op) (s : Formula n) (hn : n ≤ b)
    (hr : ∀ a ∈ r, a < b) (hp : ∀ a ∈ p, a < b) :
    (∀ a ∈ (stepL b r p o s).2.1, a < b + (stepL b r p o s).1.length) ∧
      (∀ a ∈ (stepL b r p o s).2.2, a < b + (stepL b r p o s).1.length) := by
  have h1 := comp_out_lt s b hn
  cases o <;> cases r <;> cases p <;>
    simp_all [stepL] <;> omega

lemma stepL_sem (b : ℕ) (r p : Option ℕ) (o : Op) (s : Formula n) (y : Fin n → Bool)
    (w : List Bool) (hw : w.length = b) (hn : n ≤ b)
    (hy : ∀ i : Fin n, w.getD i.val false = y i)
    (hr : ∀ a ∈ r, a < b) (hp : ∀ a ∈ p, a < b) (c : Bool) :
    opB o (s.eval y) (rv w r || (c && pv w p)) =
      (rv ((stepL b r p o s).1.foldl step w) (stepL b r p o s).2.1 ||
        (c && pv ((stepL b r p o s).1.foldl step w) (stepL b r p o s).2.2)) := by
  have hc : ((comp s b).1.foldl step w).getD (comp s b).2 false = s.eval y := by
    rw [comp_sem s b w hw hn]
    congr 1
    funext i
    exact hy i
  have hlen1 : ((comp s b).1.foldl step w).length = b + (comp s b).1.length := by
    rw [foldl_step_len, hw]
  have hout := comp_out_lt s b hn
  have hpre1 : ∀ i < b, ((comp s b).1.foldl step w).getD i false = w.getD i false :=
    fun i hi => foldl_step_getD_lt _ _ _ (by omega)
  generalize hS : s.eval y = sv at hc
  have hst : ∀ (v : List Bool) (g : Gate) (i : ℕ), i < v.length →
      (step v g).getD i false = v.getD i false :=
    fun v g i hi => getD_append_left_lt _ _ _ hi
  cases o <;> cases r <;> cases p
  ·
    simp only [stepL, rv, pv, opB]
    generalize ((comp s b).1.foldl step w) = w1 at hc hlen1 hpre1 ⊢
    rw [hc]
    cases sv <;> cases c <;> rfl
  ·
    rename_i q
    have hq := hp q rfl
    simp only [stepL, List.foldl_append, List.foldl_cons, List.foldl_nil, rv, pv, opB]
    generalize ((comp s b).1.foldl step w) = w1 at hc hlen1 hpre1 ⊢
    rw [← hlen1, step_getD_self]
    simp only [GateOp.eval, List.map_cons, List.map_nil, hc, hpre1 q hq]
    cases sv <;> cases c <;> simp
  ·
    rename_i a
    have ha := hr a rfl
    simp only [stepL, List.foldl_append, List.foldl_cons, List.foldl_nil, rv, pv, opB]
    generalize ((comp s b).1.foldl step w) = w1 at hc hlen1 hpre1 ⊢
    rw [← hlen1, step_getD_self, hst _ _ _ (by omega), hc]
    simp only [GateOp.eval, List.map_cons, List.map_nil, hc, hpre1 a ha]
    cases sv <;> cases c <;> simp
  ·
    rename_i a q
    have ha := hr a rfl
    have hq := hp q rfl
    simp only [stepL, List.foldl_append, List.foldl_cons, List.foldl_nil, rv, pv, opB]
    generalize ((comp s b).1.foldl step w) = w1 at hc hlen1 hpre1 ⊢
    have hl2 : (step w1 ⟨GateOp.and, [(comp s b).2, a]⟩).length =
        b + (comp s b).1.length + 1 := by
      simp [step, hlen1]
    rw [← hl2, step_getD_self, hst _ _ _ (by omega), ← hlen1, step_getD_self]
    simp only [GateOp.eval, List.map_cons, List.map_nil]
    rw [hst _ _ _ (by omega), hst _ _ _ (by omega), hc, hpre1 a ha, hpre1 q hq]
    cases sv <;> cases c <;> simp
  ·
    simp only [stepL, rv, pv, opB]
    generalize ((comp s b).1.foldl step w) = w1 at hc hlen1 hpre1 ⊢
    rw [hc]
    cases sv <;> cases c <;> rfl
  ·
    rename_i q
    simp only [stepL, rv, pv, opB]
    generalize ((comp s b).1.foldl step w) = w1 at hc hlen1 hpre1 ⊢
    rw [hc, hpre1 q (hp q rfl)]
    cases sv <;> cases c <;> simp
  ·
    rename_i a
    have ha := hr a rfl
    simp only [stepL, List.foldl_append, List.foldl_cons, List.foldl_nil, rv, pv, opB]
    generalize ((comp s b).1.foldl step w) = w1 at hc hlen1 hpre1 ⊢
    rw [← hlen1, step_getD_self]
    simp only [GateOp.eval, List.map_cons, List.map_nil, hc, hpre1 a ha]
    cases sv <;> cases c <;> simp
  ·
    rename_i a q
    have ha := hr a rfl
    have hq := hp q rfl
    simp only [stepL, List.foldl_append, List.foldl_cons, List.foldl_nil, rv, pv, opB]
    generalize ((comp s b).1.foldl step w) = w1 at hc hlen1 hpre1 ⊢
    rw [← hlen1, step_getD_self, hst _ _ _ (show q < w1.length by omega)]
    simp only [GateOp.eval, List.map_cons, List.map_nil, hc, hpre1 a ha, hpre1 q hq]
    cases sv <;> cases c <;> simp

lemma proc_valid (L : List (Op × Formula n)) (b : ℕ) (r p : Option ℕ) (hn : n ≤ b)
    (hr : ∀ a ∈ r, a < b) (hp : ∀ a ∈ p, a < b) :
    (∀ a ∈ (proc L b r p).2.1, a < b + (proc L b r p).1.length) ∧
      (∀ a ∈ (proc L b r p).2.2, a < b + (proc L b r p).1.length) := by
  induction L generalizing b r p with
  | nil => simpa [proc] using ⟨hr, hp⟩
  | cons q t ih =>
    obtain ⟨o, s⟩ := q
    have hs := stepL_valid b r p o s hn hr hp
    have h := ih (b + (stepL b r p o s).1.length) (stepL b r p o s).2.1 (stepL b r p o s).2.2
      (by omega) hs.1 hs.2
    simp only [proc, List.length_append]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have := h.1 a ha; omega
    · have := h.2 a ha; omega

lemma proc_sem (L : List (Op × Formula n)) (b : ℕ) (r p : Option ℕ) (y : Fin n → Bool)
    (w : List Bool) (hw : w.length = b) (hn : n ≤ b)
    (hy : ∀ i : Fin n, w.getD i.val false = y i)
    (hr : ∀ a ∈ r, a < b) (hp : ∀ a ∈ p, a < b) (c : Bool) :
    chainEval y L (rv w r || (c && pv w p)) =
      (rv ((proc L b r p).1.foldl step w) (proc L b r p).2.1 ||
        (c && pv ((proc L b r p).1.foldl step w) (proc L b r p).2.2)) := by
  induction L generalizing b r p w with
  | nil => rfl
  | cons q t ih =>
    obtain ⟨o, s⟩ := q
    have hs := stepL_valid b r p o s hn hr hp
    have hlen : ((stepL b r p o s).1.foldl step w).length = b + (stepL b r p o s).1.length := by
      rw [foldl_step_len, hw]
    have hy' : ∀ i : Fin n, ((stepL b r p o s).1.foldl step w).getD i.val false = y i := by
      intro i
      rw [foldl_step_getD_lt _ _ _ (by omega), hy]
    have h := ih (b + (stepL b r p o s).1.length) (stepL b r p o s).2.1 (stepL b r p o s).2.2
      _ hlen (by omega) hy' hs.1 hs.2
    simp only [chainEval, List.foldl_cons] at h ⊢
    rw [stepL_sem b r p o s y w hw hn hy hr hp c]
    simp only [proc, List.foldl_append]
    exact h

lemma fin_sem (x b : ℕ) (r p : Option ℕ) (w : List Bool) (hw : w.length = b) (hx : x < b)
    (hr : ∀ a ∈ r, a < b) (hp : ∀ a ∈ p, a < b) :
    ((fin x b r p).1.foldl step w).getD (fin x b r p).2 false =
      (rv w r || (w.getD x false && pv w p)) := by
  have hxw : x < w.length := by omega
  cases r with
  | none =>
    cases p with
    | none => simp [fin, rv, pv]
    | some q =>
      simp only [fin, List.foldl_cons, List.foldl_nil, rv, pv, Bool.false_or]
      rw [← hw, step_getD_self]
      simp [GateOp.eval]
  | some a =>
    have ha := hr a rfl
    cases p with
    | none =>
      simp only [fin, List.foldl_cons, List.foldl_nil, rv, pv, Bool.and_true]
      rw [← hw, step_getD_self]
      simp [GateOp.eval]
    | some q =>
      simp only [fin, List.foldl_cons, List.foldl_nil, rv, pv]
      have hl : (step w ⟨GateOp.and, [x, q]⟩).length = b + 1 := by simp [step, hw]
      have e1 : (step w ⟨GateOp.and, [x, q]⟩).getD a false = w.getD a false :=
        getD_append_left_lt _ _ _ (by omega)
      have e2 : (step w ⟨GateOp.and, [x, q]⟩).getD b false =
          (w.getD x false && w.getD q false) := by
        rw [← hw, step_getD_self]; simp [GateOp.eval]
      rw [← hl, step_getD_self]
      simp only [GateOp.eval, List.map_cons, List.map_nil]
      rw [e1, e2]
      simp

lemma stepL_x (b : ℕ) (r p : Option ℕ) (o : Op) (s : Formula n) (x : ℕ) (hxb : x < b)
    (hs : ∀ i ∈ s.leaves, i.val ≠ x) (hr : ∀ a ∈ r, a ≠ x) (hp : ∀ a ∈ p, a ≠ x) :
    (∀ g ∈ (stepL b r p o s).1, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
        g.inputs.length ≤ 2 ∧ ∀ i ∈ g.inputs, i ≠ x) ∧
      (∀ a ∈ (stepL b r p o s).2.1, a ≠ x) ∧ (∀ a ∈ (stepL b r p o s).2.2, a ≠ x) := by
  have hco : (comp s b).2 ≠ x := by
    rcases comp_out_mem s b with ⟨j, hj, h⟩ | h
    · rw [h]; exact hs j hj
    · omega
  have hcg : ∀ g ∈ (comp s b).1, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
      g.inputs.length ≤ 2 ∧ ∀ i ∈ g.inputs, i ≠ x := by
    intro g hgm
    obtain ⟨h1, h2, h3⟩ := comp_gates s b g hgm
    refine ⟨h1, h2, fun i hi => ?_⟩
    rcases h3 i hi with ⟨j, hj, rfl⟩ | h
    · exact hs j hj
    · omega
  have hbx : ∀ k, b + k ≠ x := fun k => by omega
  have hsome : ∀ v, v ≠ x → ∀ a ∈ some v, a ≠ x := by
    intro v hv a ha
    rw [Option.mem_def, Option.some_inj] at ha
    exact ha ▸ hv
  have hnone : ∀ a ∈ (none : Option ℕ), a ≠ x := by simp
  have hone : ∀ (op : GateOp) (u v : ℕ), (op = GateOp.and ∨ op = GateOp.or) → u ≠ x → v ≠ x →
      ∀ g ∈ (comp s b).1 ++ [(⟨op, [u, v]⟩ : Gate)], (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
        g.inputs.length ≤ 2 ∧ ∀ i ∈ g.inputs, i ≠ x := by
    intro op u v hop hu hv g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hcg g hg
    · simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨hop, by simp, ?_⟩
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> assumption
  have htwo : ∀ (u v u' v' : ℕ), u ≠ x → v ≠ x → u' ≠ x → v' ≠ x →
      ∀ g ∈ (comp s b).1 ++ [(⟨GateOp.and, [u, v]⟩ : Gate), ⟨GateOp.and, [u', v']⟩],
        (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
        g.inputs.length ≤ 2 ∧ ∀ i ∈ g.inputs, i ≠ x := by
    intro u v u' v' hu hv hu' hv' g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hcg g hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · refine ⟨Or.inl rfl, by simp, ?_⟩
        intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> assumption
      · refine ⟨Or.inl rfl, by simp, ?_⟩
        intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> assumption
  cases o <;> cases r <;> cases p
  · exact ⟨hcg, hnone, hsome _ hco⟩
  · rename_i q
    exact ⟨hone _ _ _ (Or.inl rfl) hco (hp q rfl), hnone, hsome _ (hbx _)⟩
  · rename_i a
    exact ⟨hone _ _ _ (Or.inl rfl) hco (hr a rfl), hsome _ (hbx _), hsome _ hco⟩
  · rename_i a q
    exact ⟨htwo _ _ _ _ hco (hr a rfl) hco (hp q rfl), hsome _ (hbx _),
      hsome _ (by omega)⟩
  · exact ⟨hcg, hsome _ hco, hnone⟩
  · exact ⟨hcg, hsome _ hco, hp⟩
  · rename_i a
    exact ⟨hone _ _ _ (Or.inr rfl) hco (hr a rfl), hsome _ (hbx _), hnone⟩
  · rename_i a q
    exact ⟨hone _ _ _ (Or.inr rfl) hco (hr a rfl), hsome _ (hbx _), hp⟩

lemma proc_x (L : List (Op × Formula n)) (b : ℕ) (r p : Option ℕ) (x : ℕ) (hxb : x < b)
    (hL : ∀ q ∈ L, ∀ i ∈ q.2.leaves, i.val ≠ x) (hr : ∀ a ∈ r, a ≠ x) (hp : ∀ a ∈ p, a ≠ x) :
    (∀ g ∈ (proc L b r p).1, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
        g.inputs.length ≤ 2 ∧ ∀ i ∈ g.inputs, i ≠ x) ∧
      (∀ a ∈ (proc L b r p).2.1, a ≠ x) ∧ (∀ a ∈ (proc L b r p).2.2, a ≠ x) := by
  induction L generalizing b r p with
  | nil => simpa [proc] using ⟨hr, hp⟩
  | cons q t ih =>
    obtain ⟨o, s⟩ := q
    have hs := stepL_x b r p o s x hxb (hL (o, s) (by simp)) hr hp
    have h := ih (b + (stepL b r p o s).1.length) (stepL b r p o s).2.1 (stepL b r p o s).2.2
      (by omega) (fun q hq => hL q (by simp [hq])) hs.2.1 hs.2.2
    simp only [proc]
    refine ⟨fun g hg => ?_, h.2.1, h.2.2⟩
    rcases List.mem_append.mp hg with hg | hg
    · exact hs.1 g hg
    · exact h.1 g hg

lemma fin_gates (x b : ℕ) (r p : Option ℕ) :
    ∀ g ∈ (fin x b r p).1, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  cases r <;> cases p <;> simp [fin]

lemma tot_bound (ops : List Op) : tot ops false false ≤ ops.length + (ops.drop 1).count Op.and := by
  have key : ∀ (t : List Op),
      tot t true true ≤ t.length + t.count Op.and + 2 ∧
      tot t true false ≤ t.length + t.count Op.and + 1 ∧
      tot t false true ≤ t.length + t.count Op.and + 1 := by
    intro t
    induction t with
    | nil => simp [tot]
    | cons o t ih =>
      cases o <;> simp [tot] <;> omega
  cases ops with
  | nil => simp [tot]
  | cons o t =>
    have := key t
    cases o <;> simp [tot] <;> omega

lemma stepL_len (b : ℕ) (r p : Option ℕ) (o : Op) (s : Formula n) (ops : List Op) :
    (stepL b r p o s).1.length + 1 +
        tot ops (stepL b r p o s).2.1.isSome (stepL b r p o s).2.2.isSome =
      s.leaves.length + tot (o :: ops) r.isSome p.isSome := by
  have h := comp_len s b
  cases o <;> cases r <;> cases p <;> simp [stepL, tot] <;> omega

lemma proc_len (L : List (Op × Formula n)) (b : ℕ) (r p : Option ℕ) :
    (proc L b r p).1.length +
        ((proc L b r p).2.1.isSome.toNat + (proc L b r p).2.2.isSome.toNat) + L.length =
      (L.map (fun q => q.2.leaves.length)).sum + tot (L.map Prod.fst) r.isSome p.isSome := by
  induction L generalizing b r p with
  | nil => simp [proc, tot]
  | cons q t ih =>
    obtain ⟨o, s⟩ := q
    have h1 := ih (b + (stepL b r p o s).1.length) (stepL b r p o s).2.1 (stepL b r p o s).2.2
    have h2 := stepL_len b r p o s (t.map Prod.fst)
    simp only [proc, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    omega

lemma fin_len (x b : ℕ) (r p : Option ℕ) :
    (fin x b r p).1.length = r.isSome.toNat + p.isSome.toNat := by
  cases r <;> cases p <;> rfl

lemma gateOp_mem {g : Gate} (h : g.op = GateOp.and ∨ g.op = GateOp.or) :
    g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
  rcases h with h | h <;> simp [h]

theorem main (n : ℕ) (φ : Formula n) (x : Fin n) (hro : ReadOnce φ)
    (hlow : LowNonconst φ x) :
    ∃ (C : Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧
      C.size ≤ n - 1 + andAbove φ x ∧ (∀ y : Fin n → Bool, C.eval (List.ofFn y) = φ.eval y) ∧
      o < n + C.size ∧
      (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < n → w ≠ x.val) ∧
        (n ≤ w → ∀ g ∈ C.gates[w - n]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧
      (∀ y : Fin n → Bool,
        (C.wires (List.ofFn y)).getD o false = φ.eval (Function.update y x false)) := by

  set L := lv φ x with hLdef
  set P := proc L n none none with hPdef
  set F := fin x.val (n + P.1.length) P.2.1 P.2.2 with hFdef
  have hxmem : x ∈ φ.leaves := mem_leaves_of_readOnce φ hro x
  have hnotmem : ∀ q ∈ L, x ∉ q.2.leaves := lv_not_mem φ x hro
  have hLx : ∀ q ∈ L, ∀ i ∈ q.2.leaves, i.val ≠ x.val := by
    intro q hq i hi heq
    exact hnotmem q hq (Fin.ext heq ▸ hi)
  have hsum : (L.map (fun q => q.2.leaves.length)).sum + 1 = n := lv_sum φ x hro
  have hvalid := proc_valid L n none none le_rfl (by simp) (by simp)
  have hpx := proc_x L n none none x.val x.isLt hLx (by simp) (by simp)

  have hlen0 : ∀ y : Fin n → Bool, (List.ofFn y).length = n := fun y => List.length_ofFn
  have hsem : ∀ (y : Fin n → Bool) (c : Bool), chainEval y L c =
      (rv (P.1.foldl step (List.ofFn y)) P.2.1 ||
        (c && pv (P.1.foldl step (List.ofFn y)) P.2.2)) := by
    intro y c
    have h := proc_sem L n none none y (List.ofFn y) (hlen0 y) le_rfl (ofFn_getD y)
      (by simp) (by simp) c
    simpa [rv, pv] using h

  have hrestr : ∀ y : Fin n → Bool,
      φ.eval (Function.update y x false) = chainEval y L false := by
    intro y
    rw [lv_chain φ x hxmem, Function.update_self]
    exact chain_update L y x false false hnotmem

  obtain ⟨a, ha⟩ : ∃ a, P.2.1 = some a := by
    cases hP : P.2.1 with
    | some a => exact ⟨a, rfl⟩
    | none =>
      exfalso
      obtain ⟨y, z, hyz⟩ := hlow
      apply hyz
      rw [hrestr y, hrestr z, hsem y false, hsem z false, hP]
      simp [rv]
  have ha_lt : a < n + P.1.length := hvalid.1 a (by rw [ha]; rfl)
  have ha_x : a ≠ x.val := hpx.2.1 a (by rw [ha]; rfl)
  have hwP_len : ∀ y : Fin n → Bool, (P.1.foldl step (List.ofFn y)).length = n + P.1.length := by
    intro y; rw [foldl_step_len, hlen0]
  have hwires : ∀ y : Fin n → Bool, (⟨P.1 ++ F.1, F.2⟩ : Circuit).wires (List.ofFn y) =
      F.1.foldl step (P.1.foldl step (List.ofFn y)) := by
    intro y; rw [wires_eq_foldl, List.foldl_append]
  refine ⟨⟨P.1 ++ F.1, F.2⟩, a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact ⟨gateOp_mem (hpx.1 g hg).1, (hpx.1 g hg).2.1⟩
    · exact ⟨gateOp_mem (fin_gates _ _ _ _ g hg).1, (fin_gates _ _ _ _ g hg).2⟩
  ·
    have h1 : P.1.length + (P.2.1.isSome.toNat + P.2.2.isSome.toNat) + L.length =
        (L.map (fun q => q.2.leaves.length)).sum + tot (L.map Prod.fst) false false :=
      proc_len L n none none
    have h2 := fin_len x.val (n + P.1.length) P.2.1 P.2.2
    have h3 := tot_bound (L.map Prod.fst)
    have h4 : (L.map Prod.fst) = levels φ x := lv_fst φ x
    have h5 : andAbove φ x = ((levels φ x).drop 1).count Op.and := rfl
    rw [h4] at h3
    rw [h4] at h1
    show (P.1 ++ F.1).length ≤ n - 1 + andAbove φ x
    rw [List.length_append, h2, h5]
    have : (levels φ x).length = L.length := by rw [← h4, List.length_map]
    omega
  ·
    intro y
    show ((⟨P.1 ++ F.1, F.2⟩ : Circuit).wires (List.ofFn y)).getD F.2 false = φ.eval y
    rw [hwires y, hFdef,
      fin_sem x.val (n + P.1.length) P.2.1 P.2.2 _ (hwP_len y) (by omega) hvalid.1 hvalid.2,
      foldl_step_getD_lt _ _ _ (by rw [hlen0]; exact x.isLt), ofFn_getD, ← hsem y (y x),
      ← lv_chain φ x hxmem]
  ·
    show a < n + (P.1 ++ F.1).length
    rw [List.length_append]; omega
  ·
    refine ⟨{w | w < n + P.1.length ∧ w ≠ x.val}, ⟨ha_lt, ha_x⟩, ?_⟩
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    obtain ⟨hw1, hw2⟩ := hw
    refine ⟨fun _ => hw2, fun hnw g hg i hi hiw => ⟨by omega, ?_⟩⟩
    have hlt : w - n < P.1.length := by omega
    have hg' : g ∈ P.1 := by
      have : (P.1 ++ F.1)[w - n]? = P.1[w - n]? := List.getElem?_append_left hlt
      change g ∈ (P.1 ++ F.1)[w - n]? at hg
      rw [this] at hg
      exact List.mem_of_getElem? hg
    exact (hpx.1 g hg').2.2 i hi
  ·
    intro y
    rw [hwires y, foldl_step_getD_lt _ _ _ (by rw [hwP_len y]; exact ha_lt), hrestr y,
      hsem y false, ha]
    simp [rv]

end PEqualNP.Outside.L_meta_98938_aux

theorem PEqualNP.Outside.L_meta_98938 : ∀ (n : ℕ) (φ : PEqualNP.ReadOnceFormula.Formula n) (x : Fin n), PEqualNP.ReadOnceFormula.ReadOnce φ → PEqualNP.ReadOnceFormula.Depends φ x → PEqualNP.ReadOnceFormula.LowNonconst φ x → ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ n - 1 + PEqualNP.ReadOnceFormula.andAbove φ x ∧ (∀ y : Fin n → Bool, C.eval (List.ofFn y) = φ.eval y) ∧ o < n + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < n → w ≠ x.val) ∧ (n ≤ w → ∀ g ∈ C.gates[w - n]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ y : Fin n → Bool, (C.wires (List.ofFn y)).getD o false = φ.eval (Function.update y x false)) :=
  fun n φ x hro _ hlow => PEqualNP.Outside.L_meta_98938_aux.main n φ x hro hlow
