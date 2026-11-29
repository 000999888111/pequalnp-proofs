import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1982_aux

noncomputable section

open Classical PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wiresOf (gs : List Gate) (x : List Bool) : List Bool :=
  (Circuit.mk gs 0).wires x

private lemma wiresOf_nil (x : List Bool) : wiresOf [] x = x := rfl

private lemma wiresOf_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    wiresOf (gs₁ ++ gs₂) x = wiresOf gs₂ (wiresOf gs₁ x) := by
  simp [wiresOf, Circuit.wires, List.foldl_append]

private lemma wiresOf_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresOf (gs ++ [g]) x =
      wiresOf gs x ++ [g.op.eval (g.inputs.map fun i => (wiresOf gs x).getD i false)] := by
  simp [wiresOf, Circuit.wires, List.foldl_append]

private lemma wiresOf_length (gs : List Gate) (x : List Bool) :
    (wiresOf gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [wiresOf_nil]
  | cons g tl ih =>
    have h1 : wiresOf (g :: tl) x = wiresOf tl (wiresOf [g] x) := by
      simpa using wiresOf_append [g] tl x
    rw [h1, ih]
    have h2 : (wiresOf [g] x).length = x.length + 1 := by
      simp [wiresOf, Circuit.wires]
    simp [List.length_cons]
    omega

private lemma wiresOf_prefix_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    wiresOf gs₁ x <+: wiresOf (gs₁ ++ gs₂) x := by
  rw [wiresOf_append]
  induction gs₂ generalizing gs₁ x with
  | nil => simp [wiresOf_nil]
  | cons g tl ih =>
    have hstep : wiresOf gs₁ x <+: wiresOf [g] (wiresOf gs₁ x) := by
      simp [wiresOf, Circuit.wires]
    have h1 : wiresOf (g :: tl) (wiresOf gs₁ x) = wiresOf tl (wiresOf [g] (wiresOf gs₁ x)) := by
      simpa using wiresOf_append [g] tl (wiresOf gs₁ x)
    rw [h1]
    have h2 := ih (gs₁ ++ [g]) x
    rw [wiresOf_append] at h2
    exact hstep.trans h2

private lemma getD_of_prefix {α : Type*} {l₁ l₂ : List α} (hp : l₁ <+: l₂)
    {i : Nat} (hi : i < l₁.length) (d : α) :
    l₂.getD i d = l₁.getD i d := by
  rcases hp with ⟨t, rfl⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma wiresOf_getD_prefix {gs₁ gs₂ : List Gate} (hp : gs₁ <+: gs₂)
    (x : List Bool) {w : Nat} (hw : w < x.length + gs₁.length) :
    (wiresOf gs₂ x).getD w false = (wiresOf gs₁ x).getD w false := by
  rcases hp with ⟨t, rfl⟩
  have hpre := wiresOf_prefix_append gs₁ t x
  have hlen : w < (wiresOf gs₁ x).length := by rw [wiresOf_length]; exact hw
  exact getD_of_prefix hpre hlen false

private def GoodMono (m : Nat) (gs : List Gate) : Prop :=
  Monotone2 ⟨gs, 0⟩ ∧ NestedCover.ReadsBack m ⟨gs, 0⟩

private lemma goodMono_nil (m : Nat) : GoodMono m [] :=
  ⟨by intro g hg; simp at hg, by intro j hj; simp at hj⟩

private lemma goodMono_snoc {m : Nat} {gs : List Gate} (hg : GoodMono m gs)
    {op : GateOp} (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    {a b : Nat} (ha : a < m + gs.length) (hb : b < m + gs.length) :
    GoodMono m (gs ++ [⟨op, [a, b]⟩]) := by
  refine ⟨?_, ?_⟩
  · intro g hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h1 | rfl
    · exact hg.1 g h1
    · exact ⟨hop, by simp⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · have hgat : NestedCover.gateAt ⟨gs ++ [⟨op, [a, b]⟩], 0⟩ j = NestedCover.gateAt ⟨gs, 0⟩ j := by
        simp [NestedCover.gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hgat] at hi
      exact hg.2 j hlt i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      have hgat : NestedCover.gateAt ⟨gs ++ [⟨op, [a, b]⟩], 0⟩ gs.length = ⟨op, [a, b]⟩ := by
        simp [NestedCover.gateAt, List.getD_eq_getElem?_getD]
      rw [hgat] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> assumption

private lemma wiresOf_snoc_and {m : Nat} (gs : List Gate) (a b : Nat) (x : List Bool)
    (hx : x.length = m) :
    (wiresOf (gs ++ [⟨GateOp.and, [a, b]⟩]) x).getD (m + gs.length) false =
      ((wiresOf gs x).getD a false && (wiresOf gs x).getD b false) := by
  have hlen : (wiresOf gs x).length = m + gs.length := by rw [wiresOf_length, hx]
  rw [wiresOf_snoc, ← hlen]
  simp [List.getD_eq_getElem?_getD, GateOp.eval]

private lemma wiresOf_snoc_or {m : Nat} (gs : List Gate) (a b : Nat) (x : List Bool)
    (hx : x.length = m) :
    (wiresOf (gs ++ [⟨GateOp.or, [a, b]⟩]) x).getD (m + gs.length) false =
      ((wiresOf gs x).getD a false || (wiresOf gs x).getD b false) := by
  have hlen : (wiresOf gs x).length = m + gs.length := by rw [wiresOf_length, hx]
  rw [wiresOf_snoc, ← hlen]
  simp [List.getD_eq_getElem?_getD, GateOp.eval]

private lemma flatMap_ofFn3_length {α : Type*} (l : List α) (g : α → Fin 3 → Bool) :
    (l.flatMap fun x => List.ofFn (g x)).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_ofFn, List.length_cons, ih]
    omega

private lemma flatMap_ofFn3_getElem? {α : Type*} (l : List α) (g : α → Fin 3 → Bool)
    {i : Nat} (hi : i < l.length) (c : Fin 3) :
    (l.flatMap fun x => List.ofFn (g x))[3 * i + c.val]? = some (g l[i] c) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      have hc : c.val < (List.ofFn (g a)).length := by simp [c.isLt]
      rw [List.getElem?_append_left hc, List.getElem?_eq_getElem hc]
      fin_cases c <;> simp
    | succ i' =>
      simp only [List.flatMap_cons, List.length_cons, List.getElem_cons_succ] at hi ⊢
      have hge : (List.ofFn (g a)).length ≤ 3 * (i' + 1) + c.val := by simp; omega
      rw [List.getElem?_append_right hge]
      have hsub : 3 * (i' + 1) + c.val - (List.ofFn (g a)).length = 3 * i' + c.val := by
        simp; omega
      rw [hsub]
      exact ih (by omega)

private def inList {k n : Nat} (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool) : List Bool :=
  ((List.finRange k).flatMap fun v => List.ofFn (A v)) ++
  ((List.finRange n).flatMap fun v => List.ofFn (B v)) ++ [false, true]

private lemma inList_length {k n : Nat} (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool) :
    (inList A B).length = 3 * (k + n) + 2 := by
  unfold inList
  simp only [List.length_append, flatMap_ofFn3_length, List.length_finRange, List.length_cons,
    List.length_nil]
  omega

private lemma inList_getD_A {k n : Nat} (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool)
    (v : Fin k) (c : Fin 3) :
    (inList A B).getD (3 * v.val + c.val) false = A v c := by
  unfold inList
  rw [List.getD_eq_getElem?_getD]
  have h1 : 3 * v.val + c.val < ((List.finRange k).flatMap fun u => List.ofFn (A u)).length := by
    rw [flatMap_ofFn3_length, List.length_finRange]; have := v.isLt; have := c.isLt; omega
  have h12 : 3 * v.val + c.val <
      (((List.finRange k).flatMap fun u => List.ofFn (A u)) ++
        ((List.finRange n).flatMap fun u => List.ofFn (B u))).length := by
    simp only [List.length_append]; omega
  rw [List.getElem?_append_left h12, List.getElem?_append_left h1]
  have hv : v.val < (List.finRange k).length := by simp [v.isLt]
  rw [flatMap_ofFn3_getElem? (List.finRange k) A hv c]
  simp

private lemma inList_getD_B {k n : Nat} (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool)
    (v : Fin n) (c : Fin 3) :
    (inList A B).getD (3 * k + 3 * v.val + c.val) false = B v c := by
  unfold inList
  rw [List.getD_eq_getElem?_getD]
  have hlenA : ((List.finRange k).flatMap fun u => List.ofFn (A u)).length = 3 * k := by
    rw [flatMap_ofFn3_length, List.length_finRange]
  have hlenB : ((List.finRange n).flatMap fun u => List.ofFn (B u)).length = 3 * n := by
    rw [flatMap_ofFn3_length, List.length_finRange]
  have h12 : 3 * k + 3 * v.val + c.val <
      (((List.finRange k).flatMap fun u => List.ofFn (A u)) ++
        ((List.finRange n).flatMap fun u => List.ofFn (B u))).length := by
    simp only [List.length_append, hlenA, hlenB]; have := v.isLt; have := c.isLt; omega
  have hge : ((List.finRange k).flatMap fun u => List.ofFn (A u)).length ≤ 3 * k + 3 * v.val + c.val := by
    omega
  rw [List.getElem?_append_left h12, List.getElem?_append_right hge]
  have hsub : 3 * k + 3 * v.val + c.val - ((List.finRange k).flatMap fun u => List.ofFn (A u)).length =
      3 * v.val + c.val := by omega
  rw [hsub]
  have hv : v.val < (List.finRange n).length := by simp [v.isLt]
  rw [flatMap_ofFn3_getElem? (List.finRange n) B hv c]
  simp

private lemma inList_getD_false {k n : Nat} (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool) :
    (inList A B).getD (3 * (k + n)) false = false := by
  unfold inList
  rw [List.getD_eq_getElem?_getD]
  have hlen : (((List.finRange k).flatMap fun u => List.ofFn (A u)) ++
      ((List.finRange n).flatMap fun u => List.ofFn (B u))).length = 3 * (k + n) := by
    simp only [List.length_append, flatMap_ofFn3_length, List.length_finRange]; omega
  rw [List.getElem?_append_right (by omega)]
  have hsub : 3 * (k + n) - (((List.finRange k).flatMap fun u => List.ofFn (A u)) ++
      ((List.finRange n).flatMap fun u => List.ofFn (B u))).length = 0 := by omega
  rw [hsub]
  rfl

private lemma inList_getD_true {k n : Nat} (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool) :
    (inList A B).getD (3 * (k + n) + 1) false = true := by
  unfold inList
  rw [List.getD_eq_getElem?_getD]
  have hlen : (((List.finRange k).flatMap fun u => List.ofFn (A u)) ++
      ((List.finRange n).flatMap fun u => List.ofFn (B u))).length = 3 * (k + n) := by
    simp only [List.length_append, flatMap_ofFn3_length, List.length_finRange]; omega
  rw [List.getElem?_append_right (by omega)]
  have hsub : 3 * (k + n) + 1 - (((List.finRange k).flatMap fun u => List.ofFn (A u)) ++
      ((List.finRange n).flatMap fun u => List.ofFn (B u))).length = 1 := by omega
  rw [hsub]
  rfl

private def varIdx {k n : Nat} (v : Sum (Fin k) (Fin n)) (c : Fin 3) : Nat :=
  match v with
  | Sum.inl i => 3 * i.val + c.val
  | Sum.inr w => 3 * k + 3 * w.val + c.val

private lemma varIdx_lt {k n : Nat} (v : Sum (Fin k) (Fin n)) (c : Fin 3) :
    varIdx v c < 3 * (k + n) := by
  cases v with
  | inl i => simp [varIdx]; have := i.isLt; have := c.isLt; omega
  | inr w => simp [varIdx]; have := w.isLt; have := c.isLt; omega

private lemma inList_getD_var {k n : Nat} (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool)
    (v : Sum (Fin k) (Fin n)) (c : Fin 3) :
    (inList A B).getD (varIdx v c) false = Sum.elim A B v c := by
  cases v with
  | inl i => simpa [varIdx] using inList_getD_A A B i c
  | inr w => simpa [varIdx] using inList_getD_B A B w c

private def litOf {k n : Nat} (v : Sum (Fin k) (Fin n)) (c : Fin 3) (b : Bool) :
    Fin (6 * (k + n)) :=
  ⟨2 * varIdx v c + b.toNat, by
    have hv := varIdx_lt v c
    cases b <;> dsimp [Bool.toNat] <;> omega⟩

private def litVert {k n : Nat} (ℓ : Fin (6 * (k + n))) : Sum (Fin k) (Fin n) :=
  let v := (ℓ.val / 2) / 3
  if h : v < k then Sum.inl ⟨v, h⟩
  else Sum.inr ⟨v - k, by have := ℓ.isLt; omega⟩

private def litCol {k n : Nat} (ℓ : Fin (6 * (k + n))) : Fin 3 :=
  ⟨(ℓ.val / 2) % 3, by omega⟩

private def litPol {k n : Nat} (ℓ : Fin (6 * (k + n))) : Bool :=
  decide (ℓ.val % 2 = 1)

private def litFlip {k n : Nat} (ℓ : Fin (6 * (k + n))) : Fin (6 * (k + n)) :=
  ⟨if ℓ.val % 2 = 0 then ℓ.val + 1 else ℓ.val - 1, by
    have := ℓ.isLt; split_ifs <;> omega⟩

private lemma litFlip_invol {k n : Nat} (ℓ : Fin (6 * (k + n))) : litFlip (litFlip ℓ) = ℓ := by
  apply Fin.ext
  dsimp only [litFlip]
  split_ifs <;> omega

private lemma litFlip_ne {k n : Nat} (ℓ : Fin (6 * (k + n))) : litFlip ℓ ≠ ℓ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [litFlip] at hv
  split_ifs at hv <;> omega

private lemma litFlip_litOf {k n : Nat} (v : Sum (Fin k) (Fin n)) (c : Fin 3) (b : Bool) :
    litFlip (litOf v c b) = litOf v c (!b) := by
  apply Fin.ext
  cases b <;> simp [litFlip, litOf]

private lemma litOf_decode {k n : Nat} (ℓ : Fin (6 * (k + n))) :
    litOf (litVert ℓ) (litCol ℓ) (litPol ℓ) = ℓ := by
  apply Fin.ext
  dsimp only [litOf, litVert, litCol, litPol]
  split_ifs with h
  · dsimp only [varIdx]
    by_cases hp : ℓ.val % 2 = 1
    · simp [hp]; omega
    · simp [hp]; omega
  · dsimp only [varIdx]
    by_cases hp : ℓ.val % 2 = 1
    · simp [hp]; omega
    · simp [hp]; omega

private lemma litVert_litOf {k n : Nat} (v : Sum (Fin k) (Fin n)) (c : Fin 3) (b : Bool) :
    litVert (litOf v c b) = v := by
  cases v with
  | inl i =>
    have hi := i.isLt; have hc := c.isLt
    dsimp only [litVert, litOf, varIdx]
    have hd : (2 * (3 * i.val + c.val) + b.toNat) / 2 / 3 = i.val := by
      cases b <;> dsimp [Bool.toNat] <;> omega
    simp [hd, hi]
  | inr w =>
    have hw := w.isLt; have hc := c.isLt
    dsimp only [litVert, litOf, varIdx]
    have hd : (2 * (3 * k + 3 * w.val + c.val) + b.toNat) / 2 / 3 = k + w.val := by
      cases b <;> dsimp [Bool.toNat] <;> omega
    have hnot : ¬ (k + w.val < k) := by omega
    simp [hd, hnot]

private lemma litCol_litOf {k n : Nat} (v : Sum (Fin k) (Fin n)) (c : Fin 3) (b : Bool) :
    litCol (litOf v c b) = c := by
  apply Fin.ext
  cases v with
  | inl i =>
    have hc := c.isLt
    dsimp only [litCol, litOf, varIdx]
    cases b <;> dsimp [Bool.toNat] <;> omega
  | inr w =>
    have hc := c.isLt
    dsimp only [litCol, litOf, varIdx]
    cases b <;> dsimp [Bool.toNat] <;> omega

private lemma litPol_litOf {k n : Nat} (v : Sum (Fin k) (Fin n)) (c : Fin 3) (b : Bool) :
    litPol (litOf v c b) = b := by
  dsimp only [litPol, litOf]
  cases b <;> simp

private lemma litVert_litFlip {k n : Nat} (ℓ : Fin (6 * (k + n))) :
    litVert (litFlip ℓ) = litVert ℓ := by
  have := litOf_decode ℓ
  conv_lhs => rw [← this, litFlip_litOf, litVert_litOf]

private lemma litCol_litFlip {k n : Nat} (ℓ : Fin (6 * (k + n))) :
    litCol (litFlip ℓ) = litCol ℓ := by
  have := litOf_decode ℓ
  conv_lhs => rw [← this, litFlip_litOf, litCol_litOf]

private lemma litPol_litFlip {k n : Nat} (ℓ : Fin (6 * (k + n))) :
    litPol (litFlip ℓ) = !(litPol ℓ) := by
  have := litOf_decode ℓ
  conv_lhs => rw [← this, litFlip_litOf, litPol_litOf]

private def thirdCol (c₁ c₂ : Fin 3) : Fin 3 :=
  ⟨(3 - c₁.val - c₂.val) % 3, by omega⟩

private lemma thirdCol_comm (c₁ c₂ : Fin 3) : thirdCol c₁ c₂ = thirdCol c₂ c₁ := by
  fin_cases c₁ <;> fin_cases c₂ <;> decide

private lemma thirdCol_ne {c₁ c₂ : Fin 3} (h : c₁ ≠ c₂) :
    thirdCol c₁ c₂ ≠ c₁ ∧ thirdCol c₁ c₂ ≠ c₂ := by
  fin_cases c₁ <;> fin_cases c₂ <;> simp_all [thirdCol]

private lemma thirdCol_cases {c₁ c₂ c : Fin 3} (h : c₁ ≠ c₂) :
    c = c₁ ∨ c = c₂ ∨ c = thirdCol c₁ c₂ := by
  fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c <;> simp_all [thirdCol]

private def baseWire {k n : Nat} (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (u v : Fin (6 * (k + n))) : Nat :=
  let wF := 3 * (k + n)
  let wT := 3 * (k + n) + 1
  if u = v then wF
  else
    let vu := litVert u; let cu := litCol u; let pu := litPol u
    let vv := litVert v; let cv := litCol v; let pv := litPol v
    if pu = true ∧ pv = false then
      if vu = vv then
        if cu = cv then
          if edge vu vu then wF else varIdx vu cu
        else wF
      else
        if cu = cv then
          if edge vu vv ∨ edge vv vu then wF else wT
        else wT
    else if pu = false ∧ pv = true then
      match vu, vv with
      | Sum.inr w1, Sum.inr w2 =>
        if w1 = w2 ∧ cu ≠ cv then varIdx (Sum.inr w1 : Sum (Fin k) (Fin n)) (thirdCol cu cv) else wT
      | _, _ => wT
    else wT

private lemma baseWire_lt {k n : Nat} (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (u v : Fin (6 * (k + n))) :
    baseWire edge u v < 3 * (k + n) + 2 := by
  dsimp only [baseWire]
  by_cases h0 : u = v
  · rw [if_pos h0]; omega
  · rw [if_neg h0]
    by_cases h1 : litPol u = true ∧ litPol v = false
    · rw [if_pos h1]
      split_ifs
      all_goals try omega
      have := varIdx_lt (litVert u) (litCol u); omega
    · rw [if_neg h1]
      by_cases h2 : litPol u = false ∧ litPol v = true
      · rw [if_pos h2]
        cases litVert u with
        | inl _ => dsimp only; omega
        | inr w1 =>
          cases litVert v with
          | inl _ => dsimp only; omega
          | inr w2 =>
            dsimp only
            split_ifs
            · have := varIdx_lt (Sum.inr w1 : Sum (Fin k) (Fin n)) (thirdCol (litCol u) (litCol v))
              omega
            · omega
      · rw [if_neg h2]; omega

private def impEdge {k n : Nat} (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool)
    (u v : Fin (6 * (k + n))) : Prop :=
  (inList A B).getD (baseWire edge u v) false = false ∧ u ≠ v

private lemma baseWire_eval_iff {k n : Nat}
    (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool)
    (u v : Fin (6 * (k + n))) :
    (inList A B).getD (baseWire edge u v) false = true ↔ ¬ (u = v ∨ impEdge edge A B u v) := by
  unfold impEdge
  by_cases huv : u = v
  · subst huv
    have hbw : baseWire edge u u = 3 * (k + n) := by simp [baseWire]
    rw [hbw, inList_getD_false]
    simp
  · cases h : (inList A B).getD (baseWire edge u v) false <;> simp [huv]

private lemma baseWire_flip {k n : Nat}
    (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (u v : Fin (6 * (k + n))) :
    baseWire edge (litFlip v) (litFlip u) = baseWire edge u v := by
  dsimp only [baseWire]
  have hfeq : (litFlip v = litFlip u) ↔ (u = v) := by
    constructor
    · intro h
      have := congrArg litFlip h
      rw [litFlip_invol, litFlip_invol] at this
      exact this.symm
    · intro h; rw [h]
  simp only [hfeq, litVert_litFlip, litCol_litFlip, litPol_litFlip]
  by_cases h0 : u = v
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    cases hpv : litPol v <;> cases hpu : litPol u
    · simp
    · simp only [Bool.not_false, Bool.not_true, and_self, ↓reduceIte, Bool.false_eq_true,
        and_false]
      by_cases hv : litVert u = litVert v
      · have hv' : litVert v = litVert u := hv.symm
        rw [if_pos hv', if_pos hv]
        by_cases hc : litCol u = litCol v
        · have hc' : litCol v = litCol u := hc.symm
          rw [if_pos hc', if_pos hc, hv, hc]
        · have hc' : litCol v ≠ litCol u := Ne.symm hc
          rw [if_neg hc', if_neg hc]
      · have hv' : litVert v ≠ litVert u := Ne.symm hv
        rw [if_neg hv', if_neg hv]
        by_cases hc : litCol u = litCol v
        · have hc' : litCol v = litCol u := hc.symm
          have hor : (edge (litVert v) (litVert u) ∨ edge (litVert u) (litVert v)) ↔
              (edge (litVert u) (litVert v) ∨ edge (litVert v) (litVert u)) := or_comm
          rw [if_pos hc', if_pos hc]
          simp only [hor]
        · have hc' : litCol v ≠ litCol u := Ne.symm hc
          rw [if_neg hc', if_neg hc]
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, false_and, ↓reduceIte,
        and_self]
      cases litVert u with
      | inl _ => cases litVert v <;> rfl
      | inr w1 =>
        cases litVert v with
        | inl _ => rfl
        | inr w2 =>
          dsimp only
          have hiff : (w2 = w1 ∧ litCol v ≠ litCol u) ↔ (w1 = w2 ∧ litCol u ≠ litCol v) := by
            constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a.symm, b.symm⟩
          by_cases hcond : w1 = w2 ∧ litCol u ≠ litCol v
          · have hcond' : w2 = w1 ∧ litCol v ≠ litCol u := hiff.mpr hcond
            rw [if_pos hcond', if_pos hcond, hcond.1, thirdCol_comm]
          · have hcond' : ¬ (w2 = w1 ∧ litCol v ≠ litCol u) := fun h => hcond (hiff.mp h)
            rw [if_neg hcond', if_neg hcond]
    · simp

private lemma impEdge_flip {k n : Nat}
    (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool)
    {u v : Fin (6 * (k + n))} (h : impEdge edge A B u v) :
    impEdge edge A B (litFlip v) (litFlip u) := by
  refine ⟨?_, ?_⟩
  · rw [baseWire_flip]; exact h.1
  · intro heq
    have := congrArg litFlip heq
    rw [litFlip_invol, litFlip_invol] at this
    exact h.2 this.symm

private def ReachUpTo {L : Nat} (E : Fin L → Fin L → Prop) : Nat → Fin L → Fin L → Prop
  | 0, u, v => u = v ∨ E u v
  | r + 1, u, v =>
    ReachUpTo E r u v ∨ ∃ hr : r < L, ReachUpTo E r u ⟨r, hr⟩ ∧ ReachUpTo E r ⟨r, hr⟩ v

private lemma reachUpTo_to_rtg {L : Nat} {E : Fin L → Fin L → Prop} :
    ∀ (r : Nat) (u v : Fin L), ReachUpTo E r u v → Relation.ReflTransGen E u v := by
  intro r
  induction r with
  | zero =>
    intro u v h
    rcases h with rfl | he
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single he
  | succ r ih =>
    intro u v h
    rcases h with h1 | ⟨hr, h2, h3⟩
    · exact ih u v h1
    · exact (ih u ⟨r, hr⟩ h2).trans (ih ⟨r, hr⟩ v h3)

private lemma reachUpTo_succ_left {L : Nat} {E : Fin L → Fin L → Prop} {r : Nat} (hr : r < L)
    (u : Fin L) (h : ReachUpTo E (r + 1) u ⟨r, hr⟩) :
    ReachUpTo E r u ⟨r, hr⟩ := by
  rcases h with h1 | ⟨_, h2, _⟩
  · exact h1
  · exact h2

private lemma reachUpTo_succ_right {L : Nat} {E : Fin L → Fin L → Prop} {r : Nat} (hr : r < L)
    (v : Fin L) (h : ReachUpTo E (r + 1) ⟨r, hr⟩ v) :
    ReachUpTo E r ⟨r, hr⟩ v := by
  rcases h with h1 | ⟨_, _, h3⟩
  · exact h1
  · exact h3

private def PathChain {L : Nat} (E : Fin L → Fin L → Prop) : Fin L → List (Fin L) → Fin L → Prop
  | u, [], v => u = v ∨ E u v
  | u, m :: tl, v => (u = m ∨ E u m) ∧ PathChain E m tl v

private lemma pathChain_append {L : Nat} {E : Fin L → Fin L → Prop}
    {u v : Fin L} {l₁ l₂ : List (Fin L)} {m : Fin L}
    (h : PathChain E u (l₁ ++ m :: l₂) v) :
    PathChain E u l₁ m ∧ PathChain E m l₂ v := by
  induction l₁ generalizing u with
  | nil =>
    simpa [PathChain] using h
  | cons a tl ih =>
    rcases h with ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := ih h2
    exact ⟨⟨h1, h3⟩, h4⟩

private lemma pathChain_to_reachUpTo {L : Nat} {E : Fin L → Fin L → Prop} :
    ∀ (r : Nat) (mid : List (Fin L)) (u v : Fin L),
      (∀ x ∈ mid, x.val < r) → PathChain E u mid v → ReachUpTo E r u v := by
  intro r
  induction r with
  | zero =>
    intro mid u v hlt hp
    cases mid with
    | nil => exact hp
    | cons a tl =>
      have := hlt a (List.mem_cons_self ..)
      omega
  | succ r ih =>
    intro mid
    have hstrong : ∀ (len : Nat) (mid : List (Fin L)), mid.length ≤ len →
        ∀ (u v : Fin L), (∀ x ∈ mid, x.val < r + 1) → PathChain E u mid v →
          ReachUpTo E (r + 1) u v := by
      intro len
      induction len with
      | zero =>
        intro mid hlen u v _ hp
        cases mid with
        | nil => exact Or.inl (ih [] u v (by simp) hp)
        | cons _ _ => simp at hlen
      | succ len ih_len =>
        intro mid hlen u v hlt hp
        by_cases hsmall : ∀ x ∈ mid, x.val < r
        · exact Or.inl (ih mid u v hsmall hp)
        · push Not at hsmall
          obtain ⟨x, hxmem, hxge⟩ := hsmall
          have hxlt := hlt x hxmem
          have hxeq : x.val = r := by omega
          have hr : r < L := hxeq ▸ x.isLt
          have hxfin : x = ⟨r, hr⟩ := Fin.ext hxeq
          subst hxfin
          obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hxmem
          obtain ⟨hp1, hp2⟩ := pathChain_append hp
          have hlen1 : l₁.length ≤ len := by simp at hlen; omega
          have hlen2 : l₂.length ≤ len := by simp at hlen; omega
          have hlt1 : ∀ y ∈ l₁, y.val < r + 1 := fun y hy => hlt y (by simp [hy])
          have hlt2 : ∀ y ∈ l₂, y.val < r + 1 := fun y hy => hlt y (by simp [hy])
          have hr1 : ReachUpTo E r u ⟨r, hr⟩ :=
            reachUpTo_succ_left hr u (ih_len l₁ hlen1 u ⟨r, hr⟩ hlt1 hp1)
          have hr2 : ReachUpTo E r ⟨r, hr⟩ v :=
            reachUpTo_succ_right hr v (ih_len l₂ hlen2 ⟨r, hr⟩ v hlt2 hp2)
          exact Or.inr ⟨hr, hr1, hr2⟩
    intro u v hlt hp
    exact hstrong mid.length mid le_rfl u v hlt hp

private lemma rtg_to_pathChain {L : Nat} {E : Fin L → Fin L → Prop} {u v : Fin L}
    (h : Relation.ReflTransGen E u v) : ∃ mid : List (Fin L), PathChain E u mid v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], Or.inl rfl⟩
  | @head a b hab _ ih =>
    obtain ⟨mid, hmid⟩ := ih
    exact ⟨b :: mid, ⟨Or.inr hab, hmid⟩⟩

private lemma rtg_iff_reachUpTo {L : Nat} {E : Fin L → Fin L → Prop} (u v : Fin L) :
    Relation.ReflTransGen E u v ↔ ReachUpTo E L u v := by
  constructor
  · intro h
    obtain ⟨mid, hmid⟩ := rtg_to_pathChain h
    exact pathChain_to_reachUpTo L mid u v (fun x _ => x.isLt) hmid
  · exact reachUpTo_to_rtg L u v

private lemma reach_flip {k n : Nat}
    {edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop}
    {A : Fin k → Fin 3 → Bool} {B : Fin n → Fin 3 → Bool}
    {u v : Fin (6 * (k + n))}
    (h : Relation.ReflTransGen (impEdge edge A B) u v) :
    Relation.ReflTransGen (impEdge edge A B) (litFlip v) (litFlip u) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact (Relation.ReflTransGen.single (impEdge_flip edge A B hstep)).trans ih

private def GoodSet {k n : Nat} (E : Fin (6 * (k + n)) → Fin (6 * (k + n)) → Prop)
    (S : Finset (Fin (6 * (k + n)))) : Prop :=
  (∀ ℓ, ¬ (Relation.ReflTransGen E ℓ (litFlip ℓ) ∧ Relation.ReflTransGen E (litFlip ℓ) ℓ)) ∧
  ∀ s₁ ∈ S, ∀ s₂ ∈ S, ¬ Relation.ReflTransGen E s₁ (litFlip s₂)

private lemma goodSet_step {k n : Nat}
    {edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop}
    {A : Fin k → Fin 3 → Bool} {B : Fin n → Fin 3 → Bool}
    {S : Finset (Fin (6 * (k + n)))}
    (hS : GoodSet (impEdge edge A B) S) (ℓ : Fin (6 * (k + n))) :
    GoodSet (impEdge edge A B) (insert ℓ S) ∨
    GoodSet (impEdge edge A B) (insert (litFlip ℓ) S) := by
  let E := impEdge edge A B
  have hrf : ∀ {x y}, Relation.ReflTransGen E x y →
      Relation.ReflTransGen E (litFlip y) (litFlip x) := reach_flip
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h1, h2⟩
  have hfail1 : Relation.ReflTransGen E ℓ (litFlip ℓ) ∨
      ∃ s₁ ∈ S, Relation.ReflTransGen E s₁ (litFlip ℓ) := by
    by_contra hno
    push Not at hno
    apply h1
    refine ⟨hS.1, ?_⟩
    intro a ha b hb hr
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hno.1 hr
    · have := hrf hr
      rw [litFlip_invol] at this
      exact hno.2 b hb this
    · exact hno.2 a ha hr
    · exact hS.2 a ha b hb hr
  have hfail2 : Relation.ReflTransGen E (litFlip ℓ) ℓ ∨
      ∃ s₂ ∈ S, Relation.ReflTransGen E s₂ ℓ := by
    by_contra hno
    push Not at hno
    apply h2
    refine ⟨hS.1, ?_⟩
    intro a ha b hb hr
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rw [litFlip_invol] at hr
      exact hno.1 hr
    · have := hrf hr
      rw [litFlip_invol, litFlip_invol] at this
      exact hno.2 b hb this
    · rw [litFlip_invol] at hr
      exact hno.2 a ha hr
    · exact hS.2 a ha b hb hr
  rcases hfail1 with ha | ⟨s₁, hs₁, ha⟩ <;> rcases hfail2 with hb | ⟨s₂, hs₂, hb⟩
  · exact hS.1 ℓ ⟨ha, hb⟩
  · have hstep : Relation.ReflTransGen E s₂ (litFlip s₂) := by
      have h1' := hb.trans ha
      have h2' := hrf hb
      exact h1'.trans h2'
    exact hS.2 s₂ hs₂ s₂ hs₂ hstep
  · have hstep : Relation.ReflTransGen E s₁ (litFlip s₁) := by
      have h1' := ha.trans hb
      have h2' := hrf ha
      rw [litFlip_invol] at h2'
      exact h1'.trans h2'
    exact hS.2 s₁ hs₁ s₁ hs₁ hstep
  · have hstep : Relation.ReflTransGen E s₁ (litFlip s₂) := by
      have h2' := hrf hb
      exact ha.trans h2'
    exact hS.2 s₁ hs₁ s₂ hs₂ hstep

private lemma goodSet_extend {k n : Nat}
    {edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop}
    {A : Fin k → Fin 3 → Bool} {B : Fin n → Fin 3 → Bool}
    (ls : List (Fin (6 * (k + n))))
    {S : Finset (Fin (6 * (k + n)))} (hS : GoodSet (impEdge edge A B) S) :
    ∃ S' : Finset (Fin (6 * (k + n))), S ⊆ S' ∧ GoodSet (impEdge edge A B) S' ∧
      ∀ ℓ ∈ ls, ℓ ∈ S' ∨ litFlip ℓ ∈ S' := by
  induction ls generalizing S with
  | nil => exact ⟨S, Finset.Subset.refl S, hS, by simp⟩
  | cons a tl ih =>
    rcases goodSet_step hS a with h1 | h2
    · obtain ⟨S', hsub, hg, hall⟩ := ih h1
      refine ⟨S', (Finset.subset_insert a S).trans hsub, hg, fun ℓ hℓ => ?_⟩
      rcases List.mem_cons.mp hℓ with rfl | htl
      · exact Or.inl (hsub (Finset.mem_insert_self ..))
      · exact hall ℓ htl
    · obtain ⟨S', hsub, hg, hall⟩ := ih h2
      refine ⟨S', (Finset.subset_insert (litFlip a) S).trans hsub, hg, fun ℓ hℓ => ?_⟩
      rcases List.mem_cons.mp hℓ with rfl | htl
      · exact Or.inr (hsub (Finset.mem_insert_self ..))
      · exact hall ℓ htl

private lemma twoSat_iff {k n : Nat}
    (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool)
    (R : Finset (Fin (6 * (k + n)))) :
    (∃ σ : Fin (6 * (k + n)) → Bool,
      (∀ ℓ, σ (litFlip ℓ) = !(σ ℓ)) ∧
      (∀ u v, impEdge edge A B u v → σ u = true → σ v = true) ∧
      (∀ r ∈ R, σ r = true)) ↔
    GoodSet (impEdge edge A B) R := by
  let E := impEdge edge A B
  constructor
  · rintro ⟨σ, hflip, himp, hR⟩
    have hreach : ∀ {u v}, Relation.ReflTransGen E u v → σ u = true → σ v = true := by
      intro u v hr
      induction hr with
      | refl => exact id
      | tail _ hstep ih => exact fun h => himp _ _ hstep (ih h)
    refine ⟨?_, ?_⟩
    · intro ℓ ⟨h1, h2⟩
      cases hσ : σ ℓ
      · have hf : σ (litFlip ℓ) = true := by rw [hflip, hσ]; rfl
        have := hreach h2 hf
        rw [hσ] at this; exact Bool.false_ne_true this
      · have hf : σ (litFlip ℓ) = true := hreach h1 hσ
        rw [hflip, hσ] at hf; exact Bool.false_ne_true hf
    · intro s₁ hs₁ s₂ hs₂ hr
      have hf : σ (litFlip s₂) = true := hreach hr (hR s₁ hs₁)
      rw [hflip, hR s₂ hs₂] at hf
      exact Bool.false_ne_true hf
  · intro hG
    obtain ⟨S', hsub, hG', hall⟩ := goodSet_extend (List.finRange (6 * (k + n))) hG
    let σ : Fin (6 * (k + n)) → Bool := fun ℓ => decide (ℓ ∈ S')
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro ℓ
      have hcov : ℓ ∈ S' ∨ litFlip ℓ ∈ S' := hall ℓ (List.mem_finRange ℓ)
      have hnotboth : ¬ (ℓ ∈ S' ∧ litFlip ℓ ∈ S') := by
        rintro ⟨h1, h2⟩
        have := hG'.2 ℓ h1 (litFlip ℓ) h2
        rw [litFlip_invol] at this
        exact this Relation.ReflTransGen.refl
      by_cases h : ℓ ∈ S'
      · have h2 : litFlip ℓ ∉ S' := fun hf => hnotboth ⟨h, hf⟩
        simp [σ, h, h2]
      · have h2 : litFlip ℓ ∈ S' := hcov.resolve_left h
        simp [σ, h, h2]
    · intro u v he hu
      simp only [σ, decide_eq_true_eq] at hu ⊢
      by_contra hv
      have hfv : litFlip v ∈ S' := (hall v (List.mem_finRange v)).resolve_left hv
      have := hG'.2 u hu (litFlip v) hfv
      rw [litFlip_invol] at this
      exact this (Relation.ReflTransGen.single he)
    · intro r hr
      simp [σ, hsub hr]

private lemma coloring_iff_twoSat {k n : Nat}
    (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool)
    (hB : ∀ v : Fin n, ∃ c : Fin 3, B v c = false)
    (U : Fin k → Prop) (x : Fin k → Fin 3) :
    (∃ f : Sum (Fin k) (Fin n) → Fin 3,
      (∀ v, Sum.elim U (fun _ => True) v → Sum.elim A B v (f v) = true) ∧
      (∀ u v, Sum.elim U (fun _ => True) u → Sum.elim U (fun _ => True) v → edge u v → f u ≠ f v) ∧
      (∀ i, U i → f (Sum.inl i) = x i)) ↔
    GoodSet (impEdge edge A B)
      ((Finset.univ.filter fun i : Fin k => U i).image fun i => litOf (Sum.inl i) (x i) true) := by
  let R : Finset (Fin (6 * (k + n))) :=
    (Finset.univ.filter fun i : Fin k => U i).image fun i => litOf (Sum.inl i) (x i) true
  rw [← twoSat_iff edge A B R]
  constructor
  · rintro ⟨f, hallow, hedge, hx⟩
    let val : Sum (Fin k) (Fin n) → Fin 3 → Bool := fun v c =>
      match v with
      | Sum.inl i => decide (U i ∧ f (Sum.inl i) = c)
      | Sum.inr w => decide (f (Sum.inr w) = c)
    let σ : Fin (6 * (k + n)) → Bool := fun ℓ =>
      if litPol ℓ then val (litVert ℓ) (litCol ℓ) else !(val (litVert ℓ) (litCol ℓ))
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro ℓ
      simp only [σ, litVert_litFlip, litCol_litFlip, litPol_litFlip]
      cases litPol ℓ <;> simp
    · intro u v he hu
      have hbw : (inList A B).getD (baseWire edge u v) false = false := he.1
      have huv : u ≠ v := he.2
      unfold baseWire at hbw
      rw [if_neg huv] at hbw
      by_cases hpf : litPol u = true ∧ litPol v = false
      · rw [if_pos hpf] at hbw
        have hu' : val (litVert u) (litCol u) = true := by simpa [σ, hpf.1] using hu
        have hlive_u : Sum.elim U (fun _ => True) (litVert u) ∧ f (litVert u) = litCol u := by
          cases hvu : litVert u with
          | inl i =>
            rw [hvu] at hu'; simp only [val, decide_eq_true_eq] at hu'; exact hu'
          | inr w =>
            rw [hvu] at hu'; simp only [val, decide_eq_true_eq] at hu'; exact ⟨trivial, hu'⟩
        by_cases hv_eq : litVert u = litVert v
        · rw [if_pos hv_eq] at hbw
          by_cases hc_eq : litCol u = litCol v
          · rw [if_pos hc_eq] at hbw
            by_cases hloop : edge (litVert u) (litVert u)
            · exact False.elim (hedge _ _ hlive_u.1 hlive_u.1 hloop rfl)
            · rw [if_neg hloop, inList_getD_var] at hbw
              have ha := hallow (litVert u) hlive_u.1
              rw [hlive_u.2, hbw] at ha
              exact False.elim (Bool.false_ne_true ha)
          · simp only [σ, hpf.2, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
            cases hvv : litVert v with
            | inl i =>
              rw [hvv] at hv_eq; rw [hv_eq] at hlive_u
              simp only [val, decide_eq_false_iff_not, not_and]
              intro _; rw [hlive_u.2]; exact hc_eq
            | inr w =>
              rw [hvv] at hv_eq; rw [hv_eq] at hlive_u
              simp only [val, decide_eq_false_iff_not]
              rw [hlive_u.2]; exact hc_eq
        · rw [if_neg hv_eq] at hbw
          by_cases hc_eq : litCol u = litCol v
          · rw [if_pos hc_eq] at hbw
            by_cases hed : edge (litVert u) (litVert v) ∨ edge (litVert v) (litVert u)
            · simp only [σ, hpf.2, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
              by_contra hvalv
              have hvalv' : val (litVert v) (litCol v) = true := Bool.eq_true_of_not_eq_false hvalv
              have hlive_v : Sum.elim U (fun _ => True) (litVert v) ∧ f (litVert v) = litCol v := by
                cases hvv : litVert v with
                | inl i =>
                  rw [hvv] at hvalv'; simp only [val, decide_eq_true_eq] at hvalv'; exact hvalv'
                | inr w =>
                  rw [hvv] at hvalv'; simp only [val, decide_eq_true_eq] at hvalv'; exact ⟨trivial, hvalv'⟩
              have hfeq : f (litVert u) = f (litVert v) := by rw [hlive_u.2, hlive_v.2, hc_eq]
              rcases hed with he1 | he2
              · exact hedge _ _ hlive_u.1 hlive_v.1 he1 hfeq
              · exact hedge _ _ hlive_v.1 hlive_u.1 he2 hfeq.symm
            · rw [if_neg hed, inList_getD_true] at hbw
              exact Bool.noConfusion hbw
          · rw [if_neg hc_eq, inList_getD_true] at hbw
            exact Bool.noConfusion hbw
      · rw [if_neg hpf] at hbw
        by_cases hfp : litPol u = false ∧ litPol v = true
        · rw [if_pos hfp] at hbw
          cases hvu : litVert u with
          | inl i =>
            rw [hvu] at hbw; dsimp only at hbw; rw [inList_getD_true] at hbw; exact Bool.noConfusion hbw
          | inr w1 =>
            cases hvv : litVert v with
            | inl j =>
              rw [hvu, hvv] at hbw; dsimp only at hbw; rw [inList_getD_true] at hbw; exact Bool.noConfusion hbw
            | inr w2 =>
              rw [hvu, hvv] at hbw
              dsimp only at hbw
              by_cases hcond : w1 = w2 ∧ litCol u ≠ litCol v
              · rw [if_pos hcond, inList_getD_var] at hbw
                dsimp only [Sum.elim] at hbw
                have hu' : val (Sum.inr w1) (litCol u) = false := by
                  simpa [σ, hfp.1, hvu] using hu
                have hfne1 : f (Sum.inr w1) ≠ litCol u := by simpa [val] using hu'
                have ha := hallow (Sum.inr w1) trivial
                dsimp only [Sum.elim] at ha
                have hfne3 : f (Sum.inr w1) ≠ thirdCol (litCol u) (litCol v) := by
                  intro heq; rw [heq, hbw] at ha; exact Bool.false_ne_true ha
                have hfeq2 : f (Sum.inr w1) = litCol v := by
                  rcases thirdCol_cases hcond.2 (c := f (Sum.inr w1)) with h | h | h
                  · exact False.elim (hfne1 h)
                  · exact h
                  · exact False.elim (hfne3 h)
                simp [σ, hfp.2, hvv, val, ← hcond.1, hfeq2]
              · rw [if_neg hcond, inList_getD_true] at hbw
                exact Bool.noConfusion hbw
        · rw [if_neg hfp, inList_getD_true] at hbw
          exact Bool.noConfusion hbw
    · intro r hr
      simp only [R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨i, hiU, rfl⟩ := hr
      simp [σ, litVert_litOf, litCol_litOf, litPol_litOf, val, hiU, hx i hiU]
  · rintro ⟨σ, hflip, himp, hR⟩
    have hpos_allow : ∀ (v : Sum (Fin k) (Fin n)) (c : Fin 3),
        σ (litOf v c true) = true → Sum.elim A B v c = true := by
      intro v c hσ
      by_contra hno
      have hfa : Sum.elim A B v c = false := Bool.eq_false_iff.mpr hno
      have hbw : (inList A B).getD (baseWire edge (litOf v c true) (litOf v c false)) false = false := by
        unfold baseWire
        have hne : litOf v c true ≠ litOf v c false := by
          intro h; have := congrArg litPol h; simp [litPol_litOf] at this
        rw [if_neg hne]
        simp only [litVert_litOf, litCol_litOf, litPol_litOf, and_self, ↓reduceIte]
        split_ifs
        · exact inList_getD_false A B
        · rw [inList_getD_var]; exact hfa
      have he : impEdge edge A B (litOf v c true) (litOf v c false) :=
        ⟨hbw, by intro h; have := congrArg litPol h; simp [litPol_litOf] at this⟩
      have hneg := himp _ _ he hσ
      have hfl : litOf v c false = litFlip (litOf v c true) := by rw [litFlip_litOf]; rfl
      rw [hfl, hflip, hσ] at hneg
      exact Bool.false_ne_true hneg
    have hpos_edge : ∀ (u v : Sum (Fin k) (Fin n)) (c : Fin 3),
        edge u v → σ (litOf u c true) = true → σ (litOf v c true) = true → False := by
      intro u v c hed hu hv
      have hne : litOf u c true ≠ litOf v c false := by
        intro h; have := congrArg litPol h; simp [litPol_litOf] at this
      have hbw : (inList A B).getD (baseWire edge (litOf u c true) (litOf v c false)) false = false := by
        unfold baseWire
        rw [if_neg hne]
        simp only [litVert_litOf, litCol_litOf, litPol_litOf, and_self, ↓reduceIte]
        by_cases huv : u = v
        · subst huv; simp only [hed, ↓reduceIte]; exact inList_getD_false A B
        · simp only [huv, hed, true_or, ↓reduceIte]; exact inList_getD_false A B
      have hneg := himp _ _ ⟨hbw, hne⟩ hu
      have hfl : litOf v c false = litFlip (litOf v c true) := by rw [litFlip_litOf]; rfl
      rw [hfl, hflip, hv] at hneg
      exact Bool.false_ne_true hneg
    have hint_ex : ∀ w : Fin n, ∃ c : Fin 3, σ (litOf (Sum.inr w) c true) = true := by
      intro w
      obtain ⟨c0, hc0⟩ := hB w
      let c1 : Fin 3 := ⟨(c0.val + 1) % 3, by omega⟩
      let c2 : Fin 3 := ⟨(c0.val + 2) % 3, by omega⟩
      have hc12 : c1 ≠ c2 := by fin_cases c0 <;> decide
      have hthird : thirdCol c1 c2 = c0 := by fin_cases c0 <;> decide
      by_cases h1 : σ (litOf (Sum.inr w) c1 true) = true
      · exact ⟨c1, h1⟩
      · have h1f : σ (litOf (Sum.inr w) c1 false) = true := by
          have hfl : litOf (Sum.inr w : Sum (Fin k) (Fin n)) c1 false =
              litFlip (litOf (Sum.inr w : Sum (Fin k) (Fin n)) c1 true) := by
            rw [litFlip_litOf]; rfl
          rw [hfl, hflip]
          cases h : σ (litOf (Sum.inr w) c1 true)
          · rfl
          · exact False.elim (h1 h)
        have hne : litOf (Sum.inr w : Sum (Fin k) (Fin n)) c1 false ≠
            litOf (Sum.inr w : Sum (Fin k) (Fin n)) c2 true := by
          intro h; have := congrArg litPol h; simp [litPol_litOf] at this
        have hbw : (inList A B).getD (baseWire edge (litOf (Sum.inr w) c1 false) (litOf (Sum.inr w) c2 true)) false = false := by
          unfold baseWire
          rw [if_neg hne]
          simp only [litVert_litOf, litCol_litOf, litPol_litOf, Bool.false_eq_true, false_and,
            true_and, ↓reduceIte, hthird]
          rw [if_pos hc12, inList_getD_var]
          exact hc0
        exact ⟨c2, himp _ _ ⟨hbw, hne⟩ h1f⟩
    let f : Sum (Fin k) (Fin n) → Fin 3 := fun v =>
      match v with
      | Sum.inl i => x i
      | Sum.inr w => (hint_ex w).choose
    have hf_sat : ∀ v, Sum.elim U (fun _ => True) v → σ (litOf v (f v) true) = true := by
      intro v hv
      cases v with
      | inl i =>
        dsimp only [Sum.elim] at hv
        dsimp only [f]
        apply hR
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩, rfl⟩
      | inr w =>
        exact (hint_ex w).choose_spec
    refine ⟨f, ?_, ?_, fun i _ => rfl⟩
    · intro v hv
      exact hpos_allow v (f v) (hf_sat v hv)
    · intro u v hu hv hed hfeq
      exact hpos_edge u v (f u) hed (hf_sat u hu) (hfeq ▸ hf_sat v hv)

private lemma build_fw_stage {k n : Nat}
    (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (r : Nat) (hr : r < 6 * (k + n))
    (gs₀ : List Gate) (hg₀ : GoodMono (3 * (k + n) + 2) gs₀)
    (w₀ : Fin (6 * (k + n)) → Fin (6 * (k + n)) → Nat)
    (hw₀ : ∀ u v, w₀ u v < 3 * (k + n) + 2 + gs₀.length)
    (hev₀ : ∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool) u v,
      (wiresOf gs₀ (inList A B)).getD (w₀ u v) false = true ↔
        ¬ ReachUpTo (impEdge edge A B) r u v) :
    ∃ (gs₁ : List Gate) (w₁ : Fin (6 * (k + n)) → Fin (6 * (k + n)) → Nat),
      GoodMono (3 * (k + n) + 2) gs₁ ∧
      gs₁.length = gs₀.length + 2 * (6 * (k + n)) * (6 * (k + n)) ∧
      (∀ u v, w₁ u v < 3 * (k + n) + 2 + gs₁.length) ∧
      ∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool) u v,
        (wiresOf gs₁ (inList A B)).getD (w₁ u v) false = true ↔
          ¬ ReachUpTo (impEdge edge A B) (r + 1) u v := by
  let L := 6 * (k + n)
  let I := 3 * (k + n) + 2
  let rF : Fin L := ⟨r, hr⟩
  let allPairs : List (Fin L × Fin L) :=
    (List.finRange L).flatMap fun u => (List.finRange L).map fun v => (u, v)
  have hbuild_list : ∀ (ps : List (Fin L × Fin L)),
      ∃ (gs : List Gate) (w : Fin L → Fin L → Nat),
        gs₀ <+: gs ∧ GoodMono I gs ∧
        gs.length = gs₀.length + 2 * ps.length ∧
        (∀ u v, w u v < I + gs.length) ∧
        (∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool) u v,
          (u, v) ∈ ps →
          ((wiresOf gs (inList A B)).getD (w u v) false = true ↔
            ¬ ReachUpTo (impEdge edge A B) (r + 1) u v)) := by
    intro ps
    induction ps with
    | nil =>
      refine ⟨gs₀, w₀, List.prefix_refl gs₀, hg₀, by simp, hw₀, by simp⟩
    | cons p tl ih =>
      rcases p with ⟨u0, v0⟩
      obtain ⟨gs, w, hp, hg, hlen, hwlt, htl⟩ := ih
      have hlen_le := hp.length_le
      have h1 : w₀ u0 rF < I + gs.length := by have := hw₀ u0 rF; omega
      have h2 : w₀ rF v0 < I + gs.length := by have := hw₀ rF v0; omega
      have h3 : w₀ u0 v0 < I + gs.length := by have := hw₀ u0 v0; omega
      let gsA := gs ++ [⟨GateOp.or, [w₀ u0 rF, w₀ rF v0]⟩]
      have hpA : gs <+: gsA := List.prefix_append gs _
      have hgA : GoodMono I gsA := goodMono_snoc hg (Or.inr rfl) h1 h2
      have h3' : w₀ u0 v0 < I + gsA.length := by simp [gsA]; omega
      have hor_lt : I + gs.length < I + gsA.length := by simp [gsA]
      let gsB := gsA ++ [⟨GateOp.and, [w₀ u0 v0, I + gs.length]⟩]
      have hpB : gsA <+: gsB := List.prefix_append gsA _
      have hgB : GoodMono I gsB := goodMono_snoc hgA (Or.inl rfl) h3' hor_lt
      let wNew : Fin L → Fin L → Nat := fun u v =>
        if u = u0 ∧ v = v0 then I + gsA.length else w u v
      refine ⟨gsB, wNew, (hp.trans hpA).trans hpB, hgB, ?_, ?_, ?_⟩
      · simp only [gsB, gsA, List.length_append, List.length_cons, List.length_nil]
        omega
      · intro u v
        dsimp only [wNew]
        split_ifs
        · simp [gsB]
        · have := hwlt u v; simp only [gsB, gsA, List.length_append, List.length_singleton]; omega
      · intro A B u v hmem
        have hxlen : (inList A B).length = I := inList_length A B
        by_cases heq : u = u0 ∧ v = v0
        · rcases heq with ⟨rfl, rfl⟩
          dsimp only [wNew]
          rw [if_pos ⟨rfl, rfl⟩]
          rw [wiresOf_snoc_and gsA (w₀ u v) (I + gs.length) (inList A B) hxlen]
          rw [wiresOf_snoc_or gs (w₀ u rF) (w₀ rF v) (inList A B) hxlen]
          have hpre_uv : (wiresOf gsA (inList A B)).getD (w₀ u v) false =
              (wiresOf gs₀ (inList A B)).getD (w₀ u v) false :=
            wiresOf_getD_prefix (hp.trans hpA) (inList A B) (by rw [hxlen]; exact hw₀ u v)
          have hpre_ur : (wiresOf gs (inList A B)).getD (w₀ u rF) false =
              (wiresOf gs₀ (inList A B)).getD (w₀ u rF) false :=
            wiresOf_getD_prefix hp (inList A B) (by rw [hxlen]; exact hw₀ u rF)
          have hpre_rv : (wiresOf gs (inList A B)).getD (w₀ rF v) false =
              (wiresOf gs₀ (inList A B)).getD (w₀ rF v) false :=
            wiresOf_getD_prefix hp (inList A B) (by rw [hxlen]; exact hw₀ rF v)
          rw [hpre_uv, hpre_ur, hpre_rv]
          simp only [Bool.and_eq_true, Bool.or_eq_true, hev₀ A B]
          simp only [ReachUpTo, not_or, not_exists, not_and]
          constructor
          · rintro ⟨ha, hb⟩
            refine ⟨ha, fun _ h1' h2' => ?_⟩
            rcases hb with hno1 | hno2
            · exact hno1 h1'
            · exact hno2 h2'
          · rintro ⟨ha, hb⟩
            refine ⟨ha, ?_⟩
            by_cases h1' : ReachUpTo (impEdge edge A B) r u rF
            · exact Or.inr (hb hr h1')
            · exact Or.inl h1'
        · have hmem_tl : (u, v) ∈ tl := by
            rcases List.mem_cons.mp hmem with h | h
            · exact False.elim (heq (Prod.mk.inj h))
            · exact h
          dsimp only [wNew]
          rw [if_neg heq]
          rw [wiresOf_getD_prefix (hpA.trans hpB) (inList A B) (by rw [hxlen]; exact hwlt u v)]
          exact htl A B u v hmem_tl
  obtain ⟨gs, w, _, hg, hlen, hwlt, hall⟩ := hbuild_list allPairs
  have hplen : allPairs.length = L * L := by
    simp only [allPairs, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, smul_eq_mul]
  refine ⟨gs, w, hg, ?_, hwlt, ?_⟩
  · rw [hlen, hplen]; ring
  · intro A B u v
    apply hall A B u v
    simp [allPairs]

private lemma build_fw {k n : Nat}
    (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop) :
    ∀ (r : Nat), r ≤ 6 * (k + n) →
    ∃ (gs : List Gate) (w : Fin (6 * (k + n)) → Fin (6 * (k + n)) → Nat),
      GoodMono (3 * (k + n) + 2) gs ∧
      gs.length = 2 * r * (6 * (k + n)) * (6 * (k + n)) ∧
      (∀ u v, w u v < 3 * (k + n) + 2 + gs.length) ∧
      ∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool) u v,
        (wiresOf gs (inList A B)).getD (w u v) false = true ↔
          ¬ ReachUpTo (impEdge edge A B) r u v := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨[], baseWire edge, goodMono_nil _, by simp, fun u v => by simpa using baseWire_lt edge u v, ?_⟩
    intro A B u v
    simpa [wiresOf_nil, ReachUpTo] using baseWire_eval_iff edge A B u v
  | succ r ih =>
    intro hle
    obtain ⟨gs₀, w₀, hg₀, hlen₀, hw₀, hev₀⟩ := ih (by omega)
    obtain ⟨gs₁, w₁, hg₁, hlen₁, hw₁, hev₁⟩ :=
      build_fw_stage edge r (by omega) gs₀ hg₀ w₀ hw₀ hev₀
    refine ⟨gs₁, w₁, hg₁, ?_, hw₁, hev₁⟩
    rw [hlen₁, hlen₀]; ring

private lemma build_and_fold {m : Nat} (gs : List Gate) (hg : GoodMono m gs)
    (acc : Nat) (hacc : acc < m + gs.length)
    (ws : List Nat) (hws : ∀ w ∈ ws, w < m + gs.length) :
    ∃ (gs' : List Gate) (w : Nat),
      gs <+: gs' ∧ GoodMono m gs' ∧ gs'.length = gs.length + ws.length ∧
      w < m + gs'.length ∧
      ∀ x : List Bool, x.length = m →
        ((wiresOf gs' x).getD w false = true ↔
          (wiresOf gs x).getD acc false = true ∧
          ∀ a ∈ ws, (wiresOf gs x).getD a false = true) := by
  induction ws generalizing gs acc with
  | nil =>
    exact ⟨gs, acc, List.prefix_refl gs, hg, by simp, hacc, fun _ _ => by simp⟩
  | cons a tl ih =>
    have ha : a < m + gs.length := hws a (List.mem_cons_self ..)
    let gs₁ := gs ++ [⟨GateOp.and, [acc, a]⟩]
    have hp₁ : gs <+: gs₁ := List.prefix_append gs _
    have hg₁ : GoodMono m gs₁ := goodMono_snoc hg (Or.inl rfl) hacc ha
    have hacc₁ : m + gs.length < m + gs₁.length := by simp [gs₁]
    have htl : ∀ w ∈ tl, w < m + gs₁.length := by
      intro w hw; have := hws w (List.mem_cons_of_mem a hw); simp only [gs₁, List.length_append, List.length_singleton]; omega
    obtain ⟨gs₂, w, hp₂, hg₂, hlen₂, hw₂, hev₂⟩ := ih gs₁ hg₁ (m + gs.length) hacc₁ htl
    refine ⟨gs₂, w, hp₁.trans hp₂, hg₂, ?_, hw₂, fun x hx => ?_⟩
    · simp only [gs₁, List.length_append, List.length_cons, List.length_nil] at hlen₂ ⊢; omega
    · rw [hev₂ x hx, wiresOf_snoc_and gs acc a x hx]
      simp only [Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      have htl_eq : (∀ b ∈ tl, (wiresOf gs₁ x).getD b false = true) ↔
          (∀ b ∈ tl, (wiresOf gs x).getD b false = true) := by
        constructor <;> intro h b hb
        · rw [← wiresOf_getD_prefix hp₁ x (by rw [hx]; exact hws b (List.mem_cons_of_mem a hb))]
          exact h b hb
        · rw [wiresOf_getD_prefix hp₁ x (by rw [hx]; exact hws b (List.mem_cons_of_mem a hb))]
          exact h b hb
      rw [htl_eq]
      tauto

private lemma build_base_ok {k n : Nat}
    (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (gs₀ : List Gate) (hg₀ : GoodMono (3 * (k + n) + 2) gs₀)
    (w₀ : Fin (6 * (k + n)) → Fin (6 * (k + n)) → Nat)
    (hw₀ : ∀ u v, w₀ u v < 3 * (k + n) + 2 + gs₀.length)
    (hev₀ : ∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool) u v,
      (wiresOf gs₀ (inList A B)).getD (w₀ u v) false = true ↔
        ¬ Relation.ReflTransGen (impEdge edge A B) u v) :
    ∃ (gs₁ : List Gate) (wOut : Nat),
      gs₀ <+: gs₁ ∧ GoodMono (3 * (k + n) + 2) gs₁ ∧
      gs₁.length = gs₀.length + 12 * (k + n) ∧
      wOut < 3 * (k + n) + 2 + gs₁.length ∧
      ∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool),
        ((wiresOf gs₁ (inList A B)).getD wOut false = true ↔
          ∀ ℓ : Fin (6 * (k + n)),
            ¬ (Relation.ReflTransGen (impEdge edge A B) ℓ (litFlip ℓ) ∧
               Relation.ReflTransGen (impEdge edge A B) (litFlip ℓ) ℓ)) := by
  let L := 6 * (k + n)
  let I := 3 * (k + n) + 2
  have hbuild_ors : ∀ (ls : List (Fin L)),
      ∃ (gs : List Gate) (ws : List Nat),
        gs₀ <+: gs ∧ GoodMono I gs ∧
        gs.length = gs₀.length + ls.length ∧ ws.length = ls.length ∧
        (∀ w ∈ ws, w < I + gs.length) ∧
        ∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool),
          ((∀ w ∈ ws, (wiresOf gs (inList A B)).getD w false = true) ↔
            ∀ ℓ ∈ ls, ¬ (Relation.ReflTransGen (impEdge edge A B) ℓ (litFlip ℓ) ∧
                         Relation.ReflTransGen (impEdge edge A B) (litFlip ℓ) ℓ)) := by
    intro ls
    induction ls with
    | nil =>
      exact ⟨gs₀, [], List.prefix_refl gs₀, hg₀, by simp, rfl, by simp, fun _ _ => by simp⟩
    | cons ℓ tl ih =>
      obtain ⟨gs, ws, hp, hg, hlen, hwlen, hwlt, htl⟩ := ih
      have hlen_le := hp.length_le
      have h1 : w₀ ℓ (litFlip ℓ) < I + gs.length := by have := hw₀ ℓ (litFlip ℓ); omega
      have h2 : w₀ (litFlip ℓ) ℓ < I + gs.length := by have := hw₀ (litFlip ℓ) ℓ; omega
      let gs' := gs ++ [⟨GateOp.or, [w₀ ℓ (litFlip ℓ), w₀ (litFlip ℓ) ℓ]⟩]
      have hp' : gs <+: gs' := List.prefix_append gs _
      have hg' : GoodMono I gs' := goodMono_snoc hg (Or.inr rfl) h1 h2
      refine ⟨gs', (I + gs.length) :: ws, hp.trans hp', hg', ?_, ?_, ?_, ?_⟩
      · simp only [gs', List.length_append, List.length_cons, List.length_nil]; omega
      · simp [hwlen]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · simp [gs']
        · have := hwlt w hw'; simp only [gs', List.length_append, List.length_singleton]; omega
      · intro A B
        have hxlen : (inList A B).length = I := inList_length A B
        simp only [List.mem_cons, forall_eq_or_imp]
        have hhead : (wiresOf gs' (inList A B)).getD (I + gs.length) false = true ↔
            ¬ (Relation.ReflTransGen (impEdge edge A B) ℓ (litFlip ℓ) ∧
               Relation.ReflTransGen (impEdge edge A B) (litFlip ℓ) ℓ) := by
          rw [wiresOf_snoc_or gs _ _ (inList A B) hxlen]
          rw [wiresOf_getD_prefix hp (inList A B) (by rw [hxlen]; exact hw₀ ℓ (litFlip ℓ))]
          rw [wiresOf_getD_prefix hp (inList A B) (by rw [hxlen]; exact hw₀ (litFlip ℓ) ℓ)]
          simp only [Bool.or_eq_true, hev₀ A B]
          tauto
        have htail : (∀ w ∈ ws, (wiresOf gs' (inList A B)).getD w false = true) ↔
            ∀ a ∈ tl, ¬ (Relation.ReflTransGen (impEdge edge A B) a (litFlip a) ∧
                         Relation.ReflTransGen (impEdge edge A B) (litFlip a) a) := by
          rw [← htl A B]
          constructor <;> intro h w hw
          · rw [← wiresOf_getD_prefix hp' (inList A B) (by rw [hxlen]; exact hwlt w hw)]
            exact h w hw
          · rw [wiresOf_getD_prefix hp' (inList A B) (by rw [hxlen]; exact hwlt w hw)]
            exact h w hw
        rw [hhead, htail]
  obtain ⟨gsA, ws, hpA, hgA, hlenA, hwlen, hws_lt, hA_ev⟩ := hbuild_ors (List.finRange L)
  have hwT_lt : 3 * (k + n) + 1 < I + gsA.length := by omega
  obtain ⟨gsB, wOut, hpB, hgB, hlenB, hwOut, hB_ev⟩ :=
    build_and_fold gsA hgA (3 * (k + n) + 1) hwT_lt ws hws_lt
  refine ⟨gsB, wOut, hpA.trans hpB, hgB, ?_, hwOut, ?_⟩
  · rw [hlenB, hlenA, hwlen, List.length_finRange]; dsimp only [L]; omega
  · intro A B
    have hxlen : (inList A B).length = I := inList_length A B
    rw [hB_ev (inList A B) hxlen]
    have hT : (wiresOf gsA (inList A B)).getD (3 * (k + n) + 1) false = true := by
      have hp0 : ([] : List Gate) <+: gsA := List.nil_prefix
      rw [wiresOf_getD_prefix hp0 (inList A B) (by rw [hxlen]; omega), wiresOf_nil]
      exact inList_getD_true A B
    rw [hT, hA_ev A B]
    simp only [true_and, List.mem_finRange, true_implies]
    exact Iff.rfl

private lemma build_taps {k n : Nat}
    (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (gs₀ : List Gate) (hg₀ : GoodMono (3 * (k + n) + 2) gs₀)
    (w₀ : Fin (6 * (k + n)) → Fin (6 * (k + n)) → Nat)
    (hw₀ : ∀ u v, w₀ u v < 3 * (k + n) + 2 + gs₀.length)
    (hev₀ : ∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool) u v,
      (wiresOf gs₀ (inList A B)).getD (w₀ u v) false = true ↔
        ¬ Relation.ReflTransGen (impEdge edge A B) u v)
    (wOut : Nat) (hwOut : wOut < 3 * (k + n) + 2 + gs₀.length)
    (hevOut : ∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool),
      ((wiresOf gs₀ (inList A B)).getD wOut false = true ↔
        ∀ ℓ : Fin (6 * (k + n)),
          ¬ (Relation.ReflTransGen (impEdge edge A B) ℓ (litFlip ℓ) ∧
             Relation.ReflTransGen (impEdge edge A B) (litFlip ℓ) ℓ))) :
    ∃ (gs₁ : List Gate) (tap : Fin k → Fin 3 → Fin k → Fin 3 → Nat),
      gs₀ <+: gs₁ ∧ GoodMono (3 * (k + n) + 2) gs₁ ∧
      gs₁.length = gs₀.length + 27 * k * k ∧
      (∀ i a j b, tap i a j b < 3 * (k + n) + 2 + gs₁.length) ∧
      ∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool) i a j b,
        ((wiresOf gs₁ (inList A B)).getD (tap i a j b) false = true ↔
          (∀ ℓ : Fin (6 * (k + n)),
            ¬ (Relation.ReflTransGen (impEdge edge A B) ℓ (litFlip ℓ) ∧
               Relation.ReflTransGen (impEdge edge A B) (litFlip ℓ) ℓ)) ∧
          ¬ Relation.ReflTransGen (impEdge edge A B) (litOf (Sum.inl i) a true) (litOf (Sum.inl i) a false) ∧
          ¬ Relation.ReflTransGen (impEdge edge A B) (litOf (Sum.inl j) b true) (litOf (Sum.inl j) b false) ∧
          ¬ Relation.ReflTransGen (impEdge edge A B) (litOf (Sum.inl i) a true) (litOf (Sum.inl j) b false)) := by
  let I := 3 * (k + n) + 2
  let Q := (Fin k × Fin 3) × (Fin k × Fin 3)
  let allQ : List Q :=
    (List.finRange k).flatMap fun i =>
      (List.finRange 3).flatMap fun a =>
        (List.finRange k).flatMap fun j =>
          (List.finRange 3).map fun b => ((i, a), (j, b))
  have hbuild_q : ∀ (qs : List Q),
      ∃ (gs : List Gate) (tap : Fin k → Fin 3 → Fin k → Fin 3 → Nat),
        gs₀ <+: gs ∧ GoodMono I gs ∧
        gs.length = gs₀.length + 3 * qs.length ∧
        (∀ i a j b, tap i a j b < I + gs.length) ∧
        ∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool) i a j b,
          ((i, a), (j, b)) ∈ qs →
          ((wiresOf gs (inList A B)).getD (tap i a j b) false = true ↔
            (∀ ℓ : Fin (6 * (k + n)),
              ¬ (Relation.ReflTransGen (impEdge edge A B) ℓ (litFlip ℓ) ∧
                 Relation.ReflTransGen (impEdge edge A B) (litFlip ℓ) ℓ)) ∧
            ¬ Relation.ReflTransGen (impEdge edge A B) (litOf (Sum.inl i) a true) (litOf (Sum.inl i) a false) ∧
            ¬ Relation.ReflTransGen (impEdge edge A B) (litOf (Sum.inl j) b true) (litOf (Sum.inl j) b false) ∧
            ¬ Relation.ReflTransGen (impEdge edge A B) (litOf (Sum.inl i) a true) (litOf (Sum.inl j) b false)) := by
    intro qs
    induction qs with
    | nil =>
      refine ⟨gs₀, fun _ _ _ _ => wOut, List.prefix_refl gs₀, hg₀, by simp, fun _ _ _ _ => hwOut, by simp⟩
    | cons q tl ih =>
      rcases q with ⟨⟨i0, a0⟩, ⟨j0, b0⟩⟩
      obtain ⟨gs, tap, hp, hg, hlen, htap_lt, htl⟩ := ih
      have hlen_le := hp.length_le
      let lia := litOf (Sum.inl i0 : Sum (Fin k) (Fin n)) a0 true
      let nia := litOf (Sum.inl i0 : Sum (Fin k) (Fin n)) a0 false
      let ljb := litOf (Sum.inl j0 : Sum (Fin k) (Fin n)) b0 true
      let njb := litOf (Sum.inl j0 : Sum (Fin k) (Fin n)) b0 false
      have ho_lt : wOut < I + gs.length := by omega
      have h1_lt : w₀ lia nia < I + gs.length := by have := hw₀ lia nia; omega
      have h2_lt : w₀ ljb njb < I + gs.length := by have := hw₀ ljb njb; omega
      have h3_lt : w₀ lia njb < I + gs.length := by have := hw₀ lia njb; omega
      let gs1 := gs ++ [⟨GateOp.and, [wOut, w₀ lia nia]⟩]
      have hp1 : gs <+: gs1 := List.prefix_append gs _
      have hg1 : GoodMono I gs1 := goodMono_snoc hg (Or.inl rfl) ho_lt h1_lt
      let gs2 := gs1 ++ [⟨GateOp.and, [I + gs.length, w₀ ljb njb]⟩]
      have hp2 : gs1 <+: gs2 := List.prefix_append gs1 _
      have hg2 : GoodMono I gs2 := goodMono_snoc hg1 (Or.inl rfl) (by simp [gs1]) (by simp [gs1]; omega)
      let gs3 := gs2 ++ [⟨GateOp.and, [I + gs1.length, w₀ lia njb]⟩]
      have hp3 : gs2 <+: gs3 := List.prefix_append gs2 _
      have hg3 : GoodMono I gs3 := goodMono_snoc hg2 (Or.inl rfl) (by simp [gs2]) (by simp [gs2, gs1]; omega)
      let tapNew : Fin k → Fin 3 → Fin k → Fin 3 → Nat := fun i a j b =>
        if i = i0 ∧ a = a0 ∧ j = j0 ∧ b = b0 then I + gs2.length else tap i a j b
      refine ⟨gs3, tapNew, ((hp.trans hp1).trans hp2).trans hp3, hg3, ?_, ?_, ?_⟩
      · simp only [gs3, gs2, gs1, List.length_append, List.length_cons, List.length_nil]
        omega
      · intro i a j b
        dsimp only [tapNew]
        split_ifs
        · simp [gs3]
        · have := htap_lt i a j b
          simp only [gs3, gs2, gs1, List.length_append, List.length_singleton]
          omega
      · intro A B i a j b hmem
        have hxlen : (inList A B).length = I := inList_length A B
        by_cases heq : i = i0 ∧ a = a0 ∧ j = j0 ∧ b = b0
        · rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          dsimp only [tapNew]
          rw [if_pos ⟨rfl, rfl, rfl, rfl⟩]
          rw [wiresOf_snoc_and gs2 _ _ (inList A B) hxlen]
          rw [wiresOf_snoc_and gs1 _ _ (inList A B) hxlen]
          rw [wiresOf_snoc_and gs _ _ (inList A B) hxlen]
          rw [wiresOf_getD_prefix (hp.trans hp1 |>.trans hp2) (inList A B) (by rw [hxlen]; exact hw₀ lia njb)]
          rw [wiresOf_getD_prefix (hp.trans hp1) (inList A B) (by rw [hxlen]; exact hw₀ ljb njb)]
          rw [wiresOf_getD_prefix hp (inList A B) (by rw [hxlen]; exact hwOut)]
          rw [wiresOf_getD_prefix hp (inList A B) (by rw [hxlen]; exact hw₀ lia nia)]
          simp only [Bool.and_eq_true, hevOut A B, hev₀ A B, lia, nia, ljb, njb]
          tauto
        · have hmem_tl : ((i, a), (j, b)) ∈ tl := by
            rcases List.mem_cons.mp hmem with h | h
            · simp only [Prod.mk.injEq] at h
              exact False.elim (heq ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩)
            · exact h
          dsimp only [tapNew]
          rw [if_neg heq]
          rw [wiresOf_getD_prefix ((hp1.trans hp2).trans hp3) (inList A B) (by rw [hxlen]; exact htap_lt i a j b)]
          exact htl A B i a j b hmem_tl
  obtain ⟨gs, tap, hp, hg, hlen, htap_lt, hall⟩ := hbuild_q allQ
  have hqlen : allQ.length = 9 * k * k := by
    simp only [allQ, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, smul_eq_mul]
    ring
  refine ⟨gs, tap, hp, hg, ?_, htap_lt, ?_⟩
  · rw [hlen, hqlen]; ring
  · intro A B i a j b
    apply hall A B i a j b
    simp [allQ]

private lemma main_elim (k n : Nat) (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop) :
    let I := 3 * (k + n) + 2
    ∃ (C : Circuit) (tap : Fin k → Fin 3 → Fin k → Fin 3 → Nat),
      Monotone2 C ∧ NestedCover.ReadsBack I C ∧
      C.size ≤ 2000 * (k + n + 1) ^ 3 ∧ C.output < I + C.size ∧
      (∀ i a j b, tap i a j b < I + C.size) ∧
      ∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool),
        (∀ v, ∃ c, B v c = false) →
        let ws := C.wires (inList A B)
        let allow : Sum (Fin k) (Fin n) → Fin 3 → Bool := Sum.elim A B
        let fits := fun (U : Fin k → Prop) (f : Sum (Fin k) (Fin n) → Fin 3) =>
          let live : Sum (Fin k) (Fin n) → Prop := Sum.elim U (fun _ => True)
          (∀ v, live v → allow v (f v) = true) ∧
            ∀ u v, live u → live v → edge u v → f u ≠ f v
        (ws.getD C.output false = true ↔ ∃ f, fits (fun _ => False) f) ∧
        (∀ i a j b, ws.getD (tap i a j b) false = true ↔
          ∃ f, fits (fun p => p = i ∨ p = j) f ∧ f (Sum.inl i) = a ∧ f (Sum.inl j) = b) ∧
        ∀ x : Fin k → Fin 3, (∃ f, fits (fun _ => True) f ∧ ∀ i, f (Sum.inl i) = x i) ↔
          ws.getD C.output false = true ∧ ∀ i j, ws.getD (tap i (x i) j (x j)) false = true := by
  dsimp only
  let I := 3 * (k + n) + 2
  let L := 6 * (k + n)
  obtain ⟨gs1, w1, hg1, hlen1, hw1, hev1⟩ := build_fw edge L le_rfl
  have hev1' : ∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool) u v,
      (wiresOf gs1 (inList A B)).getD (w1 u v) false = true ↔
        ¬ Relation.ReflTransGen (impEdge edge A B) u v := by
    intro A B u v
    rw [hev1 A B u v, rtg_iff_reachUpTo]
  obtain ⟨gs2, wOut, hp12, hg2, hlen2, hwOut, hevOut⟩ :=
    build_base_ok edge gs1 hg1 w1 hw1 hev1'
  have hw1_2 : ∀ u v, w1 u v < I + gs2.length := by
    intro u v; have := hw1 u v; have := hp12.length_le; omega
  have hev1_2 : ∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool) u v,
      (wiresOf gs2 (inList A B)).getD (w1 u v) false = true ↔
        ¬ Relation.ReflTransGen (impEdge edge A B) u v := by
    intro A B u v
    have hxlen : (inList A B).length = I := inList_length A B
    rw [wiresOf_getD_prefix hp12 (inList A B) (by rw [hxlen]; exact hw1 u v)]
    exact hev1' A B u v
  obtain ⟨gs3, tap, hp23, hg3, hlen3, htap_lt, hevTap⟩ :=
    build_taps edge gs2 hg2 w1 hw1_2 hev1_2 wOut hwOut hevOut
  let C : Circuit := ⟨gs3, wOut⟩
  have hCsize : C.size = gs3.length := rfl
  have hbound : gs3.length ≤ 2000 * (k + n + 1) ^ 3 := by
    have hkn : k ≤ k + n := Nat.le_add_right k n
    have hkk : k * k ≤ (k + n) * (k + n) := Nat.mul_le_mul hkn hkn
    have hsum : gs3.length = 2 * L * L * L + 12 * (k + n) + 27 * k * k := by
      rw [hlen3, hlen2, hlen1]
    have hS : 2 * L * L * L + 12 * (k + n) + 27 * (k + n) * (k + n) ≤ 2000 * (k + n + 1) ^ 3 := by
      dsimp only [L]
      nlinarith
    nlinarith
  have hwOut3 : wOut < I + gs3.length := by have := hp23.length_le; omega
  refine ⟨C, tap, hg3.1, hg3.2, hbound, hwOut3, htap_lt, ?_⟩
  intro A B hB
  have hxlen : (inList A B).length = I := inList_length A B
  have hOut_ev : (C.wires (inList A B)).getD wOut false = true ↔
      ∀ ℓ : Fin L, ¬ (Relation.ReflTransGen (impEdge edge A B) ℓ (litFlip ℓ) ∧
                      Relation.ReflTransGen (impEdge edge A B) (litFlip ℓ) ℓ) := by
    change (wiresOf gs3 (inList A B)).getD wOut false = true ↔ _
    rw [wiresOf_getD_prefix hp23 (inList A B) (by rw [hxlen]; exact hwOut)]
    exact hevOut A B
  have hTap_ev : ∀ i a j b, (C.wires (inList A B)).getD (tap i a j b) false = true ↔
      (∀ ℓ : Fin L, ¬ (Relation.ReflTransGen (impEdge edge A B) ℓ (litFlip ℓ) ∧
                       Relation.ReflTransGen (impEdge edge A B) (litFlip ℓ) ℓ)) ∧
      ¬ Relation.ReflTransGen (impEdge edge A B) (litOf (Sum.inl i) a true) (litOf (Sum.inl i) a false) ∧
      ¬ Relation.ReflTransGen (impEdge edge A B) (litOf (Sum.inl j) b true) (litOf (Sum.inl j) b false) ∧
      ¬ Relation.ReflTransGen (impEdge edge A B) (litOf (Sum.inl i) a true) (litOf (Sum.inl j) b false) :=
    fun i a j b => hevTap A B i a j b
  refine ⟨?_, ?_, ?_⟩
  · rw [hOut_ev]
    have hcol := coloring_iff_twoSat edge A B hB (fun _ => False) (fun _ => 0)
    have hemp : ∀ inst : DecidablePred (fun _ : Fin k => False),
        ((@Finset.filter (Fin k) (fun _ => False) inst Finset.univ).image fun i =>
          litOf (Sum.inl i : Sum (Fin k) (Fin n)) 0 true) = ∅ := by
      intro inst; ext ℓ; simp
    rw [hemp] at hcol
    constructor
    · intro hbase
      obtain ⟨f, h1, h2, _⟩ := hcol.mpr ⟨hbase, by simp⟩
      exact ⟨f, h1, h2⟩
    · rintro ⟨f, h1, h2⟩
      exact (hcol.mp ⟨f, h1, h2, by simp⟩).1
  · intro i a j b
    rw [hTap_ev i a j b]
    by_cases hij : i = j
    · subst hij
      by_cases hab : a = b
      · subst hab
        have hcol := coloring_iff_twoSat edge A B hB (fun p => p = i ∨ p = i) (fun _ => a)
        have hsing : ∀ inst : DecidablePred (fun p : Fin k => p = i ∨ p = i),
            ((@Finset.filter (Fin k) (fun p => p = i ∨ p = i) inst Finset.univ).image fun p =>
              litOf (Sum.inl p : Sum (Fin k) (Fin n)) a true) =
            {litOf (Sum.inl i : Sum (Fin k) (Fin n)) a true} := by
          intro inst; ext ℓ; simp [eq_comm]
        rw [hsing] at hcol
        constructor
        · rintro ⟨hbase, haa, _, _⟩
          have hg : GoodSet (impEdge edge A B) {litOf (Sum.inl i) a true} := by
            refine ⟨hbase, ?_⟩
            intro s1 hs1 s2 hs2
            simp only [Finset.mem_singleton] at hs1 hs2
            subst hs1; subst hs2
            rw [litFlip_litOf]
            exact haa
          obtain ⟨f, h1, h2, h3⟩ := hcol.mpr hg
          exact ⟨f, ⟨h1, h2⟩, h3 i (Or.inl rfl), h3 i (Or.inl rfl)⟩
        · rintro ⟨f, ⟨h1, h2⟩, hfa, _⟩
          have hg := hcol.mp ⟨f, h1, h2, fun p hp => by
            rcases hp with rfl | rfl <;> exact hfa⟩
          have haa : ¬ Relation.ReflTransGen (impEdge edge A B) (litOf (Sum.inl i) a true) (litOf (Sum.inl i) a false) := by
            have := hg.2 (litOf (Sum.inl i) a true) (Finset.mem_singleton_self _)
              (litOf (Sum.inl i) a true) (Finset.mem_singleton_self _)
            rw [litFlip_litOf] at this
            exact this
          exact ⟨hg.1, haa, haa, haa⟩
      · constructor
        · rintro ⟨_, _, _, hno⟩
          have hne : litOf (Sum.inl i : Sum (Fin k) (Fin n)) a true ≠
              litOf (Sum.inl i : Sum (Fin k) (Fin n)) b false := by
            intro h; have := congrArg litPol h; simp [litPol_litOf] at this
          have hbw : (inList A B).getD
              (baseWire edge (litOf (Sum.inl i : Sum (Fin k) (Fin n)) a true)
                (litOf (Sum.inl i : Sum (Fin k) (Fin n)) b false)) false = false := by
            have hidx : baseWire edge (litOf (Sum.inl i : Sum (Fin k) (Fin n)) a true)
                (litOf (Sum.inl i : Sum (Fin k) (Fin n)) b false) = 3 * (k + n) := by
              unfold baseWire
              rw [if_neg hne]
              simp [litVert_litOf, litCol_litOf, litPol_litOf, hab]
            rw [hidx, inList_getD_false]
          exact False.elim (hno (Relation.ReflTransGen.single ⟨hbw, hne⟩))
        · rintro ⟨f, _, hfa, hfb⟩
          exact False.elim (hab (hfa.symm.trans hfb))
    · let x0 : Fin k → Fin 3 := fun p => if p = i then a else b
      have hcol := coloring_iff_twoSat edge A B hB (fun p => p = i ∨ p = j) x0
      have hpair : ∀ inst : DecidablePred (fun p : Fin k => p = i ∨ p = j),
          ((@Finset.filter (Fin k) (fun p => p = i ∨ p = j) inst Finset.univ).image fun p =>
            litOf (Sum.inl p : Sum (Fin k) (Fin n)) (x0 p) true) =
          {litOf (Sum.inl i : Sum (Fin k) (Fin n)) a true,
           litOf (Sum.inl j : Sum (Fin k) (Fin n)) b true} := by
        intro inst
        ext ℓ
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨p, rfl | rfl, rfl⟩
          · exact Or.inl (by simp [x0])
          · exact Or.inr (by simp [x0, Ne.symm hij])
        · rintro (rfl | rfl)
          · exact ⟨i, Or.inl rfl, by simp [x0]⟩
          · exact ⟨j, Or.inr rfl, by simp [x0, Ne.symm hij]⟩
      rw [hpair] at hcol
      constructor
      · rintro ⟨hbase, haa, hbb, hab⟩
        have hg : GoodSet (impEdge edge A B) {litOf (Sum.inl i) a true, litOf (Sum.inl j) b true} := by
          refine ⟨hbase, ?_⟩
          intro s1 hs1 s2 hs2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs1 hs2
          rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
          · rw [litFlip_litOf]; exact haa
          · rw [litFlip_litOf]; exact hab
          · rw [litFlip_litOf]
            intro hr
            have := reach_flip hr
            rw [litFlip_litOf, litFlip_litOf] at this
            exact hab this
          · rw [litFlip_litOf]; exact hbb
        obtain ⟨f, h1, h2, h3⟩ := hcol.mpr hg
        exact ⟨f, ⟨h1, h2⟩, by simpa [x0] using h3 i (Or.inl rfl),
          by simpa [x0, Ne.symm hij] using h3 j (Or.inr rfl)⟩
      · rintro ⟨f, ⟨h1, h2⟩, hfa, hfb⟩
        have hg := hcol.mp ⟨f, h1, h2, fun p hp => by
          rcases hp with rfl | rfl
          · simpa [x0] using hfa
          · simpa [x0, Ne.symm hij] using hfb⟩
        refine ⟨hg.1, ?_, ?_, ?_⟩
        · have := hg.2 _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_self ..)
          rw [litFlip_litOf] at this; exact this
        · have := hg.2 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rw [litFlip_litOf] at this; exact this
        · have := hg.2 _ (Finset.mem_insert_self ..)
            _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rw [litFlip_litOf] at this; exact this
  · intro x
    have hcol := coloring_iff_twoSat edge A B hB (fun _ => True) x
    have hall : ∀ inst : DecidablePred (fun _ : Fin k => True),
        ((@Finset.filter (Fin k) (fun _ => True) inst Finset.univ).image fun i =>
          litOf (Sum.inl i : Sum (Fin k) (Fin n)) (x i) true) =
        Finset.univ.image fun i : Fin k => litOf (Sum.inl i : Sum (Fin k) (Fin n)) (x i) true := by
      intro inst; ext ℓ; simp
    rw [hall] at hcol
    rw [hOut_ev]
    simp only [hTap_ev]
    constructor
    · rintro ⟨f, ⟨h1, h2⟩, hfx⟩
      have hg := hcol.mp ⟨f, h1, h2, fun i _ => hfx i⟩
      refine ⟨hg.1, fun i j => ⟨hg.1, ?_, ?_, ?_⟩⟩
      · have := hg.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        rw [litFlip_litOf] at this; exact this
      · have := hg.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        rw [litFlip_litOf] at this; exact this
      · have := hg.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        rw [litFlip_litOf] at this; exact this
    · rintro ⟨hbase, hpair⟩
      have hg : GoodSet (impEdge edge A B) (Finset.univ.image fun i : Fin k => litOf (Sum.inl i) (x i) true) := by
        refine ⟨hbase, ?_⟩
        intro s1 hs1 s2 hs2
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hs1 hs2
        obtain ⟨i, rfl⟩ := hs1
        obtain ⟨j, rfl⟩ := hs2
        rw [litFlip_litOf]
        exact (hpair i j).2.2.2
      obtain ⟨f, h1, h2, h3⟩ := hcol.mpr hg
      exact ⟨f, ⟨h1, h2⟩, fun i => h3 i trivial⟩

end
end PEqualNP.Outside.L_lib_1982_aux

theorem PEqualNP.Outside.L_lib_1982 : ∀ (k n : Nat),
  let V := Sum (Fin k) (Fin n)
  ∀ edge : V → V → Prop,
  let I := 3*(k+n)+2
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Fin 3 → Fin k → Fin 3 → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧
    C.size ≤ 2000*(k+n+1)^3 ∧ C.output < I+C.size ∧
    (∀ i a j b, tap i a j b < I+C.size) ∧
    ∀ (A : Fin k → Fin 3 → Bool) (B : Fin n → Fin 3 → Bool),
      (∀ v, ∃ c, B v c = false) →
      let ws := C.wires (((List.finRange k).flatMap (fun v => List.ofFn (A v))) ++
        ((List.finRange n).flatMap (fun v => List.ofFn (B v))) ++ [false,true])
      let allow : V → Fin 3 → Bool := Sum.elim A B
      let fits := fun (U : Fin k → Prop) (f : V → Fin 3) =>
        let live : V → Prop := Sum.elim U (fun _ => True)
        (∀ v, live v → allow v (f v) = true) ∧
          ∀ u v, live u → live v → edge u v → f u ≠ f v
      (ws.getD C.output false = true ↔ ∃ f, fits (fun _ => False) f) ∧
      (∀ i a j b, ws.getD (tap i a j b) false = true ↔
        ∃ f, fits (fun p => p = i ∨ p = j) f ∧ f (Sum.inl i) = a ∧ f (Sum.inl j) = b) ∧
      ∀ x : Fin k → Fin 3, (∃ f, fits (fun _ => True) f ∧ ∀ i, f (Sum.inl i) = x i) ↔
        ws.getD C.output false = true ∧ ∀ i j, ws.getD (tap i (x i) j (x j)) false = true := by
  intro k n V edge I
  exact PEqualNP.Outside.L_lib_1982_aux.main_elim k n edge
