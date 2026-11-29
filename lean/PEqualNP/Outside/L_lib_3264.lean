import Mathlib

namespace PEqualNP.Outside.L_lib_3264

def roundSet {V : Type*} (eligible : Set V → V → Prop) : ℕ → Set V
  | 0 => ∅
  | k + 1 => roundSet eligible k ∪ {x | eligible (roundSet eligible k) x}

lemma roundSet_mono {V : Type*} (eligible : Set V → V → Prop) :
    Monotone (roundSet eligible) := by
  apply monotone_nat_of_le_succ
  intro k
  exact Set.subset_union_left

lemma roundSet_congr_history {V : Type*} {a b : Set V → V → Prop}
    {time : V → ℕ} {horizon : ℕ}
    (agree : ∀ k < horizon, ∀ x, k < time x →
      (a {y | time y ≤ k} x ↔ b {y | time y ≤ k} x)) :
    (∀ k ≤ horizon, roundSet a k = {y | time y ≤ k}) ↔
      (∀ k ≤ horizon, roundSet b k = {y | time y ≤ k}) := by
  have transfer : ∀ {f g : Set V → V → Prop},
      (∀ k < horizon, ∀ x, k < time x →
        (f {y | time y ≤ k} x ↔ g {y | time y ≤ k} x)) →
      (∀ k ≤ horizon, roundSet f k = {y | time y ≤ k}) →
      ∀ k ≤ horizon, roundSet g k = {y | time y ≤ k} := by
    intro f g hagree hf k
    induction k with
    | zero =>
        intro hk
        exact hf 0 hk
    | succ k ih =>
        intro hk
        rw [← hf (k + 1) hk]
        simp only [roundSet, ih (Nat.le_of_succ_le hk), hf k (Nat.le_of_succ_le hk)]
        ext x
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        by_cases hx : time x ≤ k
        · simp [hx]
        · simp only [hx, false_or]
          exact (hagree k (Nat.lt_of_succ_le hk) x (Nat.lt_of_not_ge hx)).symm
  exact ⟨transfer agree, transfer (fun k hk x hx => (agree k hk x hx).symm)⟩

def eligibleBy {V J : Type*} (color : V → J) (seed : V → J → Prop)
    (edge : V → V → Prop) (s : Set V) (x : V) : Prop :=
  ∀ j : J, color x ≠ j → seed x j ∨ ∃ y ∈ s, color y = j ∧ edge x y

def orderedEdge {V J : Type*} [LinearOrder J] (color : V → J)
    (edge : V × V → Prop) (x y : V) : Prop :=
  if color x < color y then edge (x, y) else edge (y, x)

noncomputable def orient {V J : Type*} [LinearOrder J] (color : V → J)
    (time : V → ℕ) : (V × V) ≃ (V × V) := by
  let f : V × V → V × V := fun e =>
    if (color e.1 < color e.2 ∧ time e.1 < time e.2) ∨
        (color e.2 < color e.1 ∧ time e.2 < time e.1) then (e.2, e.1) else e
  refine (show Function.Involutive f from ?_).toPerm f
  rintro ⟨x, y⟩
  by_cases h : (color x < color y ∧ time x < time y) ∨
      (color y < color x ∧ time y < time x)
  · have h' : (color y < color x ∧ time y < time x) ∨
        (color x < color y ∧ time x < time y) := Or.symm h
    simp [f, h, h']
  · simp [f, h]

lemma orientedEdge_eq {V J : Type*} [LinearOrder J] (color : V → J)
    (time : V → ℕ) (edge : V × V → Prop) {x y : V}
    (ht : time y < time x) (hc : color x ≠ color y) :
    edge (orient color time (x, y)) = orderedEdge color edge x y := by
  rcases lt_or_gt_of_ne hc with hxy | hyx
  · simp [orient, orderedEdge, hxy, not_lt_of_ge ht.le, not_lt_of_ge hxy.le]
  · simp [orient, orderedEdge, hyx, ht, not_lt_of_ge hyx.le]

lemma directed_history {V J : Type*} [LinearOrder J] (color : V → J)
    (time : V → ℕ) (horizon : ℕ) (seed : V → J → Prop) (edge : V × V → Prop) :
    (∀ k ≤ horizon, roundSet (eligibleBy color seed (orderedEdge color edge)) k =
      {y | time y ≤ k}) ↔
    (∀ k ≤ horizon,
      roundSet (eligibleBy color seed (fun x y => edge (orient color time (x, y)))) k =
      {y | time y ≤ k}) := by
  apply roundSet_congr_history
  intro k _ x hx
  have hedge : ∀ j : J, color x ≠ j →
      ((∃ y, time y ≤ k ∧ color y = j ∧ orderedEdge color edge x y) ↔
      (∃ y, time y ≤ k ∧ color y = j ∧ edge (orient color time (x, y)))) := by
    intro j hj
    constructor
    · rintro ⟨y, hty, hcy, he⟩
      exact ⟨y, hty, hcy, (orientedEdge_eq color time edge (hty.trans_lt hx)
        (hcy ▸ hj)).mpr he⟩
    · rintro ⟨y, hty, hcy, he⟩
      exact ⟨y, hty, hcy, (orientedEdge_eq color time edge (hty.trans_lt hx)
        (hcy ▸ hj)).mp he⟩
  exact ⟨fun ha j hj => (ha j hj).imp_right (hedge j hj).mp,
    fun hb j hj => (hb j hj).imp_right (hedge j hj).mpr⟩

lemma time_exists {V : Type*} (f : Set V → V → Prop) (h : ℕ) (x : V) :
    ∃ k, x ∈ roundSet f k ∨ h < k :=
  ⟨h + 1, Or.inr (Nat.lt_succ_self h)⟩

noncomputable def timeOf {V : Type*} (f : Set V → V → Prop) (h : ℕ)
    (x : V) : Fin (h + 2) := by
  classical
  exact ⟨Nat.find (time_exists f h x), Nat.lt_succ_of_le
    (Nat.find_min' (time_exists f h x) (Or.inr (Nat.lt_succ_self h)))⟩

lemma timeOf_le {V : Type*} (f : Set V → V → Prop) {h k : ℕ} (hk : k ≤ h)
    (x : V) : (timeOf f h x).val ≤ k ↔ x ∈ roundSet f k := by
  classical
  change Nat.find (time_exists f h x) ≤ k ↔ _
  constructor
  · intro hx
    rcases Nat.find_spec (time_exists f h x) with hmem | hlt
    · exact roundSet_mono f hx hmem
    · omega
  · intro hx
    exact Nat.find_min' (time_exists f h x) (Or.inl hx)

lemma timeOf_eq {V : Type*} (f : Set V → V → Prop) {h : ℕ} (t : V → Fin (h + 2)) :
    timeOf f h = t ↔ ∀ k ≤ h, roundSet f k = {x | (t x).val ≤ k} := by
  constructor
  · rintro rfl k hk
    ext x
    exact (timeOf_le f hk x).symm
  · intro ht
    funext x
    apply Fin.ext
    have hh : ∀ k ≤ h, (timeOf f h x).val ≤ k ↔ (t x).val ≤ k := by
      intro k hk
      rw [timeOf_le f hk, ht k hk]
      rfl
    have h₁ := (timeOf f h x).isLt
    have h₂ := (t x).isLt
    apply le_antisymm
    · by_cases hs : (t x).val ≤ h
      · exact (hh _ hs).mpr le_rfl
      · omega
    · by_cases hs : (timeOf f h x).val ≤ h
      · exact (hh _ hs).mp le_rfl
      · omega

def reassign {I A : Type*} (e : Equiv.Perm I) : Equiv.Perm (I → A) where
  toFun a := a ∘ e
  invFun a := a ∘ e.symm
  left_inv a := by ext i; simp [Function.comp_def]
  right_inv a := by ext i; simp [Function.comp_def]

lemma expectation_by_schedule {I A H : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (before after : (I → A) → H) (perm : H → Equiv.Perm I)
    (preserve : ∀ a t, before a = t ↔ after (reassign (perm t) a) = t)
    (weight : A → ℝ) (value : H → ℝ) :
    ∑ a, (∏ i, weight (a i)) * value (before a) =
    ∑ a, (∏ i, weight (a i)) * value (after a) := by
  classical
  let e : Equiv.Perm (I → A) := {
    toFun := fun a => reassign (perm (before a)) a
    invFun := fun b => (reassign (perm (after b))).symm b
    left_inv := fun a => by
      have ha := (preserve a (before a)).mp rfl
      change (reassign (perm (after (reassign (perm (before a)) a)))).symm
        (reassign (perm (before a)) a) = a
      rw [ha, Equiv.symm_apply_apply]
    right_inv := fun b => by
      let a := (reassign (perm (after b))).symm b
      have hab : reassign (perm (after b)) a = b := Equiv.apply_symm_apply _ _
      have ha : before a = after b := (preserve a (after b)).mpr (by rw [hab])
      change reassign (perm (before a)) a = b
      rw [ha, hab] }
  refine Fintype.sum_equiv e _ _ (fun a => ?_)
  change (∏ i, weight (a i)) * value (before a) =
    (∏ i, weight (a (perm (before a) i))) *
      value (after (reassign (perm (before a)) a))
  rw [(preserve a (before a)).mp rfl]
  exact congrArg (· * value (before a))
    (Equiv.prod_comp (perm (before a)) (weight ∘ a)).symm

noncomputable def directedPerm {V J : Type*} [LinearOrder J] (color : V → J)
    (t : V → ℕ) : Equiv.Perm ((V × J) ⊕ (V × V)) :=
  Equiv.sumCongr (Equiv.refl _) (orient color t)

lemma directed_expectation {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
    [LinearOrder J] (color : V → J) (h : ℕ) (weight : Bool → ℝ)
    (value : (V → Fin (h + 2)) → ℝ) :
    (∑ a : ((V × J) ⊕ (V × V)) → Bool, (∏ i, weight (a i)) *
      value (timeOf (eligibleBy color (fun x j => a (.inl (x, j)) = true)
        (orderedEdge color (fun e => a (.inr e) = true))) h)) =
    (∑ a : ((V × J) ⊕ (V × V)) → Bool, (∏ i, weight (a i)) *
      value (timeOf (eligibleBy color (fun x j => a (.inl (x, j)) = true)
        (fun x y => a (.inr (x, y)) = true)) h)) := by
  apply expectation_by_schedule _ _ (fun t => directedPerm color (fun x => (t x).val))
  intro a t
  rw [timeOf_eq, timeOf_eq]
  exact directed_history color (fun x => (t x).val) h (fun x j => a (.inl (x, j)) = true)
    (fun e => a (.inr e) = true)

lemma exists_sortPerm {m : ℕ} (t : Fin m → ℕ) :
    ∃ e : Equiv.Perm (Fin m), Monotone (t ∘ e) := by
  let key : Fin m → ℕ ×ₗ Fin m := fun i => toLex (t i, i)
  have hinj : Function.Injective key := by
    intro i j hij
    exact congrArg (fun k => (ofLex k).2) hij
  let order : LinearOrder (Fin m) := LinearOrder.lift' key hinj
  let e := @Fintype.orderIsoFinOfCardEq (Fin m) order _ m (Fintype.card_fin m)
  refine ⟨e.toEquiv, fun i j hij => ?_⟩
  have ho : @LE.le _ order.toLE (e i) (e j) := e.map_rel_iff'.2 hij
  have h : key (e i) ≤ key (e j) := ho
  rcases Prod.Lex.le_iff.mp h with hlt | heq
  · exact Nat.le_of_lt hlt
  · exact heq.1.le

noncomputable def sortPerm {m : ℕ} (t : Fin m → ℕ) : Equiv.Perm (Fin m) :=
  Classical.choose (exists_sortPerm t)

lemma sortPerm_mono {m : ℕ} (t : Fin m → ℕ) : Monotone (t ∘ sortPerm t) :=
  Classical.choose_spec (exists_sortPerm t)

noncomputable def countLe {m : ℕ} (t : Fin m → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun y => t y ≤ k).card

lemma countLe_sortPerm {m : ℕ} (t : Fin m → ℕ) (k : ℕ) (i : Fin m) :
    t (sortPerm t i) ≤ k ↔ i.val < countLe t k := by
  let s := (Finset.univ : Finset (Fin m)).filter (fun j => t (sortPerm t j) ≤ k)
  have sc : s.card = countLe t k := by
    unfold countLe
    apply Finset.card_bij (fun j _ => sortPerm t j)
    · simp [s]
    · intro j _ j' _ he
      exact (sortPerm t).injective he
    · intro j hj
      refine ⟨(sortPerm t).symm j, ?_, Equiv.apply_symm_apply _ _⟩
      simpa [s] using hj
  rw [← sc]
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ s := by
      intro j hj
      have hij := Finset.mem_Iic.mp hj
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (sortPerm_mono t hij).trans hi
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h
    omega
  · intro hi
    by_contra hh
    have hsub : s ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra hn
      have hj' : t (sortPerm t j) ≤ k := (Finset.mem_filter.mp hj).2
      exact hh ((sortPerm_mono t (le_of_not_gt hn)).trans hj')
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iio] at h
    omega

abbrev Vert (q m : ℕ) := Fin q × Fin m

abbrev Coord (q m : ℕ) := (Vert q m × Fin q) ⊕ (Vert q m × Vert q m)

def columnPerm {q m : ℕ} (e : Fin q → Equiv.Perm (Fin m)) : Equiv.Perm (Vert q m) where
  toFun y := (y.1, e y.1 y.2)
  invFun y := (y.1, (e y.1).symm y.2)
  left_inv y := by simp
  right_inv y := by simp

noncomputable def rowPerm {q m : ℕ} (t : Vert q m → ℕ) : Equiv.Perm (Coord q m) :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (columnPerm fun j => sortPerm fun i => t (j, i)))

noncomputable def classCount {q m : ℕ} (s : Set (Vert q m)) (j : Fin q) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin m => (j, i) ∈ s).card

lemma classCount_history {q m : ℕ} (t : Vert q m → ℕ) (j : Fin q) (k : ℕ) :
    classCount {y | t y ≤ k} j = countLe (fun i => t (j, i)) k := by
  simp only [classCount, countLe, Set.mem_ofPred_eq]

def streamEligible {q m : ℕ} (a : Coord q m → Bool)
    (s : Set (Vert q m)) (x : Vert q m) : Prop :=
  ∀ j : Fin q, x.1 ≠ j → a (.inl (x, j)) = true ∨
    ∃ i : Fin m, i.val < classCount s j ∧ a (.inr (x, (j, i))) = true

lemma stream_history {q m : ℕ} (a : Coord q m → Bool)
    (h : ℕ) (t : Vert q m → Fin (h + 2)) :
    timeOf (eligibleBy Prod.fst (fun x j => a (.inl (x, j)) = true)
      (fun x y => a (.inr (x, y)) = true)) h = t ↔
    timeOf (streamEligible (reassign (rowPerm fun x => (t x).val) a)) h = t := by
  rw [timeOf_eq, timeOf_eq]
  apply roundSet_congr_history
  intro k _ x _
  simp only [eligibleBy, streamEligible, classCount_history, Set.mem_ofPred_eq]
  have hex : ∀ j : Fin q,
      (∃ y : Vert q m, (t y).val ≤ k ∧ y.1 = j ∧ a (.inr (x, y)) = true) ↔
      (∃ i : Fin m, i.val < countLe (fun i => (t (j, i)).val) k ∧
        a (.inr (x, (j, sortPerm (fun i => (t (j, i)).val) i))) = true) := by
    intro j
    let e := sortPerm (fun i => (t (j, i)).val)
    constructor
    · rintro ⟨⟨j', y⟩, hy, hj, he⟩
      change j' = j at hj
      subst j'
      refine ⟨e.symm y, (countLe_sortPerm _ _ _).mp ?_, ?_⟩
      · change (t (j, e (e.symm y))).val ≤ k
        simpa using hy
      · change a (.inr (x, (j, e (e.symm y)))) = true
        simpa using he
    · rintro ⟨i, hi, he⟩
      exact ⟨(j, e i), (countLe_sortPerm _ _ _).mpr hi, rfl, he⟩
  exact ⟨fun ha j hj => (ha j hj).imp_right (hex j).mp,
    fun hb j hj => (hb j hj).imp_right (hex j).mpr⟩

lemma stream_expectation (q m h : ℕ) (weight : Bool → ℝ)
    (value : (Vert q m → Fin (h + 2)) → ℝ) :
    (∑ a : Coord q m → Bool, (∏ i, weight (a i)) *
      value (timeOf (eligibleBy Prod.fst (fun x j => a (.inl (x, j)) = true)
        (orderedEdge Prod.fst (fun e => a (.inr e) = true))) h)) =
    (∑ a : Coord q m → Bool, (∏ i, weight (a i)) *
      value (timeOf (streamEligible a) h)) := by
  rw [directed_expectation]
  exact expectation_by_schedule _ _ (fun t => rowPerm fun x => (t x).val)
    (fun a t => stream_history a h t) weight value

def bitWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def activeBits {I : Type*} (s : Finset I) (a : I → Bool) : Finset I :=
  s.filter (fun i => a i = true)

lemma activeBits_subset {I : Type*} (s : Finset I) (a : I → Bool) :
    activeBits s a ⊆ s := Finset.filter_subset _ _

lemma bernoulli_fiber {I : Type*} [Fintype I] [DecidableEq I]
    (s t : Finset I) (hts : t ⊆ s) (p : ℝ) :
    (∑ a : I → Bool, if activeBits s a = t then ∏ i, bitWeight p (a i) else 0) =
    p ^ t.card * (1 - p) ^ (s.card - t.card) := by
  let w : I → Bool → ℝ := fun i b =>
    if i ∈ s ∧ (b = true ↔ i ∈ t) = False then 0 else bitWeight p b
  have wh : ∀ i b, w i b = if i ∈ s then
      (if (b = true ↔ i ∈ t) then bitWeight p b else 0) else bitWeight p b := by
    intro i b
    by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> cases b <;> simp [w, hi, hj]
  have hp : ∀ a : I → Bool,
      (if activeBits s a = t then ∏ i, bitWeight p (a i) else 0) = ∏ i, w i (a i) := by
    intro a
    by_cases h : activeBits s a = t
    · rw [ite_eq_left h]
      apply Finset.prod_congr rfl
      intro i _
      rw [wh]
      by_cases hi : i ∈ s
      · have hi' : a i = true ↔ i ∈ t := by rw [← h, activeBits, Finset.mem_filter, and_iff_right hi]
        simp [hi, hi']
      · simp [hi]
    · rw [ite_eq_right h]
      have hex : ∃ i ∈ s, ¬ (a i = true ↔ i ∈ t) := by
        by_contra! hall
        apply h
        ext i
        by_cases hi : i ∈ s
        · simp only [activeBits, Finset.mem_filter, hi, true_and, hall i hi]
        · have ht : i ∉ t := fun hit => hi (hts hit)
          simp [activeBits, hi, ht]
      obtain ⟨i, hi, hne⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [wh, hi, hne])).symm
  simp_rw [hp]
  rw [← Fintype.prod_sum]
  have hw : ∀ i, (∑ b, w i b) = if i ∈ s then
      (if i ∈ t then p else 1 - p) else 1 := by
    intro i
    have hb : (Finset.univ : Finset Bool) = {false, true} := by decide
    by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;>
      simp [hb, wh, hi, hj, bitWeight]
  simp_rw [hw]
  rw [← Finset.prod_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun i => i ∈ t)
    (fun i => if i ∈ t then p else 1 - p)]
  have hfilter : s.filter (fun i => i ∈ t) = t := by
    ext i
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun hi => Finset.mem_filter.mpr ⟨hts hi, hi⟩⟩
  have hdiff : s.filter (fun i => i ∉ t) = s \ t := by ext i; simp
  rw [hfilter, hdiff]
  calc
    _ = (∏ _ ∈ t, p) * ∏ _ ∈ s \ t, (1 - p) := by
      congr 1
      · exact Finset.prod_congr rfl (fun i hi => ite_eq_left hi)
      · apply Finset.prod_congr rfl
        intro i hi
        simp [(Finset.mem_sdiff.mp hi).2]
    _ = _ := by rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hts]

lemma bernoulli_marginal {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (p : ℝ) (g : Finset I → ℝ) :
    (∑ a : I → Bool, (∏ i, bitWeight p (a i)) * g (activeBits s a)) =
    ∑ t ∈ s.powerset, p ^ t.card * (1 - p) ^ (s.card - t.card) * g t := by
  classical
  calc
    _ = ∑ a : I → Bool, ∑ t ∈ s.powerset,
        (if activeBits s a = t then ∏ i, bitWeight p (a i) else 0) * g t := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single (activeBits s a)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro hb
        exact (hb (Finset.mem_powerset.mpr (activeBits_subset s a))).elim
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.sum_mul, bernoulli_fiber s t (Finset.mem_powerset.mp ht)]

lemma bernoulli_pair {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : Finset I) (t : Finset J) (p : ℝ) (g : Finset I → Finset J → ℝ) :
    (∑ a : I ⊕ J → Bool, (∏ i, bitWeight p (a i)) *
      g (activeBits s (a ∘ Sum.inl)) (activeBits t (a ∘ Sum.inr))) =
    ∑ b ∈ s.powerset, p ^ b.card * (1 - p) ^ (s.card - b.card) *
      ∑ c ∈ t.powerset, p ^ c.card * (1 - p) ^ (t.card - c.card) * g b c := by
  calc
    _ = ∑ v : (I → Bool) × (J → Bool), (∏ i, bitWeight p (v.1 i)) *
        ((∏ j, bitWeight p (v.2 j)) * g (activeBits s v.1) (activeBits t v.2)) := by
      apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I J Bool)
      intro a
      rw [Fintype.prod_sum_type, mul_assoc]
      rfl
    _ = ∑ a : I → Bool, (∏ i, bitWeight p (a i)) *
        ∑ b : J → Bool, (∏ j, bitWeight p (b j)) * g (activeBits s a) (activeBits t b) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      simp only
      rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [bernoulli_marginal t]
      exact bernoulli_marginal s p (fun b =>
        ∑ c ∈ t.powerset, p ^ c.card * (1 - p) ^ (t.card - c.card) * g b c)

noncomputable def seedSlots (q m : ℕ) : Finset (Vert q m × Fin q) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact (Finset.univ ×ˢ Finset.univ).filter (fun e => e.1.1 ≠ e.2)

noncomputable def edgeSlots (q m : ℕ) : Finset (Vert q m × Vert q m) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact (Finset.univ ×ˢ Finset.univ).filter (fun e => e.1.1 < e.2.1)

def graphEligible {q m : ℕ} (b : Finset (Vert q m × Fin q))
    (c : Finset (Vert q m × Vert q m)) : Set (Vert q m) → Vert q m → Prop :=
  eligibleBy Prod.fst (fun x j => (x, j) ∈ b)
    (fun x y => (x, y) ∈ c ∨ (y, x) ∈ c)

lemma graph_bits_equiv {q m h : ℕ} (a : Coord q m → Bool) :
    timeOf (graphEligible (activeBits (seedSlots q m) (a ∘ Sum.inl))
      (activeBits (edgeSlots q m) (a ∘ Sum.inr))) h =
    timeOf (eligibleBy Prod.fst (fun x j => a (.inl (x, j)) = true)
      (orderedEdge Prod.fst (fun e => a (.inr e) = true))) h := by
  let u := timeOf (graphEligible (activeBits (seedSlots q m) (a ∘ Sum.inl))
    (activeBits (edgeSlots q m) (a ∘ Sum.inr))) h
  change u = _
  symm
  apply (timeOf_eq _ u).mpr
  apply (roundSet_congr_history (a := graphEligible
    (activeBits (seedSlots q m) (a ∘ Sum.inl))
    (activeBits (edgeSlots q m) (a ∘ Sum.inr))) ?_).mp
    ((timeOf_eq _ u).mp rfl)
  intro k _ x _
  simp only [graphEligible, eligibleBy]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  apply or_congr
  · simp [activeBits, seedSlots, hj]
  · apply exists_congr
    intro y
    apply and_congr_right
    intro _
    apply and_congr_right
    intro hy
    have hne : x.1 ≠ y.1 := hy ▸ hj
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · simp [activeBits, edgeSlots, orderedEdge, hxy, not_lt_of_ge hxy.le]
    · simp [activeBits, edgeSlots, orderedEdge, hyx, not_lt_of_ge hyx.le]

lemma graph_stream_identity (q m h : ℕ) (p : ℝ)
    (value : (Vert q m → Fin (h + 2)) → ℝ) :
    (∑ b ∈ (seedSlots q m).powerset, p ^ b.card * (1 - p) ^ ((seedSlots q m).card - b.card) *
      ∑ c ∈ (edgeSlots q m).powerset, p ^ c.card * (1 - p) ^ ((edgeSlots q m).card - c.card) *
        value (timeOf (graphEligible b c) h)) =
    (∑ a : Coord q m → Bool, (∏ i, bitWeight p (a i)) *
      value (timeOf (streamEligible a) h)) := by
  rw [← bernoulli_pair (seedSlots q m) (edgeSlots q m) p
    (fun b c => value (timeOf (graphEligible b c) h))]
  simp_rw [graph_bits_equiv]
  exact stream_expectation q m h (bitWeight p) value

noncomputable def graphRounds {q m : ℕ} (b : Finset (Vert q m × Fin q))
    (c : Finset (Vert q m × Vert q m)) : ℕ → Finset (Vert q m) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact Nat.rec ∅ (fun _ s => s ∪ Finset.univ.filter
    (fun x => ∀ j : Fin q, x.1 ≠ j → (x, j) ∈ b ∨
      ∃ y ∈ s, y.1 = j ∧ ((x, y) ∈ c ∨ (y, x) ∈ c)))

lemma graphRounds_coe {q m : ℕ} (b : Finset (Vert q m × Fin q))
    (c : Finset (Vert q m × Vert q m)) (k : ℕ) :
    (graphRounds b c k : Set (Vert q m)) = roundSet (graphEligible b c) k := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  induction k with
  | zero => simp [graphRounds, roundSet]
  | succ k ih =>
      have hh (x : Vert q m) : x ∈ graphRounds b c k ↔
          x ∈ roundSet (graphEligible b c) k := by
        change x ∈ (graphRounds b c k : Set (Vert q m)) ↔ _
        rw [ih]
      ext x
      change x ∈ graphRounds b c (k + 1) ↔ _
      have hs : graphRounds b c (k + 1) = graphRounds b c k ∪ Finset.univ.filter
          (fun x => ∀ j : Fin q, x.1 ≠ j → (x, j) ∈ b ∨
            ∃ y ∈ graphRounds b c k, y.1 = j ∧ ((x, y) ∈ c ∨ (y, x) ∈ c)) := rfl
      rw [hs]
      simp only [Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, roundSet, Set.mem_union, Set.mem_ofPred_eq,
        hh, graphEligible, eligibleBy]

noncomputable def inactive {V : Type*} [Fintype V] {h : ℕ}
    (t : V → Fin (h + 2)) : ℕ :=
  (Finset.univ.filter (fun x => h < (t x).val)).card

noncomputable def graphInactive {q m : ℕ} (b : Finset (Vert q m × Fin q))
    (c : Finset (Vert q m × Vert q m)) (h : ℕ) : ℕ := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact (Finset.univ \ graphRounds b c h).card

lemma inactive_graph {q m h : ℕ} (b : Finset (Vert q m × Fin q))
    (c : Finset (Vert q m × Vert q m)) :
    inactive (timeOf (graphEligible b c) h) = graphInactive b c h := by
  unfold inactive graphInactive
  congr 1
  ext x
  have hx : x ∈ graphRounds b c h ↔ x ∈ roundSet (graphEligible b c) h := by
    change x ∈ (graphRounds b c h : Set (Vert q m)) ↔ _
    rw [graphRounds_coe]
  simp [Finset.mem_sdiff, ← not_le, timeOf_le _ le_rfl, hx]

lemma graph_gen_identity (q m h : ℕ) (p z : ℝ) :
    (∑ b ∈ (seedSlots q m).powerset, p ^ b.card * (1 - p) ^ ((seedSlots q m).card - b.card) *
      ∑ c ∈ (edgeSlots q m).powerset, p ^ c.card * (1 - p) ^ ((edgeSlots q m).card - c.card) *
        z ^ graphInactive b c h) =
    ∑ a : Coord q m → Bool, (∏ i, bitWeight p (a i)) *
      z ^ inactive (timeOf (streamEligible a) h) := by
  simpa only [inactive_graph] using graph_stream_identity q m h p (fun t => z ^ inactive t)

lemma classCount_mono {q m : ℕ} {s u : Set (Vert q m)} (h : s ⊆ u) (j : Fin q) :
    classCount s j ≤ classCount u j := by
  classical
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hi).2⟩

def streamTest {q m : ℕ} (a : Coord q m → Bool) (n : Fin q → ℕ) :
    Set (Vert q m) :=
  {x | ∀ j : Fin q, x.1 ≠ j → a (.inl (x, j)) = true ∨
    ∃ i : Fin m, i.val < n j ∧ a (.inr (x, (j, i))) = true}

lemma streamTest_mono {q m : ℕ} (a : Coord q m → Bool) :
    Monotone (streamTest a) := by
  intro n u h x hx j hj
  rcases hx j hj with hs | ⟨i, hi, hb⟩
  · exact Or.inl hs
  · exact Or.inr ⟨i, hi.trans_le (h j), hb⟩

lemma roundSet_succ_of_mono {V : Type*} {f : Set V → V → Prop}
    (hf : Monotone (fun s => {x | f s x})) (k : ℕ) :
    roundSet f (k + 1) = {x | f (roundSet f k) x} := by
  induction k with
  | zero => simp [roundSet]
  | succ k ih =>
      change roundSet f (k + 1) ∪ {x | f (roundSet f (k + 1)) x} = _
      apply Set.union_eq_right.mpr
      calc
        roundSet f (k + 1) = {x | f (roundSet f k) x} := ih
        _ ⊆ {x | f (roundSet f (k + 1)) x} := hf (roundSet_mono f (Nat.le_succ k))

lemma streamRounds_succ {q m : ℕ} (a : Coord q m → Bool) (k : ℕ) :
    roundSet (streamEligible a) (k + 1) =
      streamTest a (classCount (roundSet (streamEligible a) k)) := by
  change roundSet (streamEligible a) (k + 1) =
    {x | streamEligible a (roundSet (streamEligible a) k) x}
  apply roundSet_succ_of_mono
  intro s t h
  exact streamTest_mono a (fun j => classCount_mono h j)

lemma classCount_empty {q m : ℕ} (j : Fin q) : classCount (∅ : Set (Vert q m)) j = 0 := by
  simp [classCount]

lemma stream_count_bracket {q m h : ℕ} {a : Coord q m → Bool}
    {lower upper : ℕ → Fin q → ℕ} (l₀ : ∀ j, lower 0 j = 0)
    (bounds : ∀ k < h, ∀ j,
      lower (k + 1) j ≤ classCount (streamTest a (lower k)) j ∧
      classCount (streamTest a (upper k)) j ≤ upper (k + 1) j) :
    ∀ k ≤ h, ∀ j, lower k j ≤ classCount (roundSet (streamEligible a) k) j ∧
      classCount (roundSet (streamEligible a) k) j ≤ upper k j := by
  intro k
  induction k with
  | zero => intro _ j; simp [roundSet, classCount_empty, l₀]
  | succ k ih =>
      intro hk j
      have hb := ih (Nat.le_of_succ_le hk)
      have hb' := bounds k (Nat.lt_of_succ_le hk) j
      rw [streamRounds_succ]
      exact ⟨hb'.1.trans (classCount_mono (streamTest_mono a (fun j => (hb j).1)) j),
        (classCount_mono (streamTest_mono a (fun j => (hb j).2)) j).trans hb'.2⟩

noncomputable def outsideCount {V : Type*} [Fintype V] (s : Set V) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => x ∉ s).card

lemma outsideCount_anti {V : Type*} [Fintype V] : Antitone (@outsideCount V _) := by
  classical
  intro s t h
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hs => (Finset.mem_filter.mp hx).2 (h hs)⟩

lemma outsideCount_roundSet {V : Type*} [Fintype V] (f : Set V → V → Prop) (h : ℕ) :
    outsideCount (roundSet f h) = inactive (timeOf f h) := by
  unfold outsideCount inactive
  congr 1
  ext x
  simp [← not_le, timeOf_le _ le_rfl]

lemma stream_fail_bracket {q m h : ℕ} {a : Coord q m → Bool}
    {lower upper : ℕ → Fin q → ℕ} (l₀ : ∀ j, lower 0 j = 0)
    (bounds : ∀ k < h, ∀ j,
      lower (k + 1) j ≤ classCount (streamTest a (lower k)) j ∧
      classCount (streamTest a (upper k)) j ≤ upper (k + 1) j) :
    outsideCount (streamTest a (upper h)) ≤ inactive (timeOf (streamEligible a) (h + 1)) ∧
    inactive (timeOf (streamEligible a) (h + 1)) ≤ outsideCount (streamTest a (lower h)) := by
  have hb := stream_count_bracket l₀ bounds h le_rfl
  rw [← outsideCount_roundSet, streamRounds_succ]
  exact ⟨outsideCount_anti (streamTest_mono a (fun j => (hb j).2)),
    outsideCount_anti (streamTest_mono a (fun j => (hb j).1))⟩

def bitExpect {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ)
    (g : (I → Bool) → ℝ) : ℝ :=
  ∑ a, (∏ i, bitWeight p (a i)) * g a

lemma bitWeight_sum (p : ℝ) : ∑ b, bitWeight p b = 1 := by
  have hb : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp [hb, bitWeight]

lemma bitExpect_one {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ) :
    bitExpect (I := I) p (fun _ => 1) = 1 := by
  simp only [bitExpect, mul_one, ← Fintype.prod_sum, bitWeight_sum, Finset.prod_const_one]

lemma bitExpect_mono {I : Type*} [Fintype I] [DecidableEq I] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) {g g' : (I → Bool) → ℝ} (hg : ∀ a, g a ≤ g' a) :
    bitExpect p g ≤ bitExpect p g' := by
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left (hg a)
  apply Finset.prod_nonneg
  intro i _
  cases a i <;> simp [bitWeight, hp, hp']

lemma bitExpect_prod {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : ℝ) (g : I → (J → Bool) → ℝ) :
    bitExpect p (fun a : I × J → Bool => ∏ i, g i (fun j => a (i, j))) =
      ∏ i, bitExpect p (g i) := by
  let e : (I × J → Bool) ≃ (I → J → Bool) := {
    toFun := fun a i j => a (i, j)
    invFun := fun f x => f x.1 x.2
    left_inv := by intro a; rfl
    right_inv := by intro f; rfl }
  simp only [bitExpect]
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro a
  rw [Fintype.prod_prod_type, Finset.prod_mul_distrib]
  rfl

lemma bitExpect_reindex {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : ℝ) (e : I ≃ J) (g : (I → Bool) → ℝ) :
    bitExpect p g = bitExpect p (fun a : J → Bool => g (a ∘ e)) := by
  unfold bitExpect
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool))
  intro a
  change (∏ i, bitWeight p (a i)) * g a =
    (∏ j, bitWeight p (a (e.symm j))) * g (fun i => a (e.symm (e i)))
  have hg : (fun i => a (e.symm (e i))) = a := by funext i; simp
  rw [hg]
  exact congrArg (· * g a) (Equiv.prod_comp e.symm (bitWeight p ∘ a)).symm

lemma bitExpect_affine {I : Type*} [Fintype I] [DecidableEq I] (p c d : ℝ)
    (g : (I → Bool) → ℝ) :
    bitExpect p (fun a => c + d * g a) = c + d * bitExpect p g := by
  have hone : ∑ a : I → Bool, ∏ i, bitWeight p (a i) = 1 := by
    simpa only [bitExpect, mul_one] using bitExpect_one (I := I) p
  simp only [bitExpect, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hone, one_mul, Finset.mul_sum]
  exact congrArg (c + ·) (Finset.sum_congr rfl (by intros; ring))

noncomputable def hitSlots (m n : ℕ) : Finset (Option (Fin m)) := by
  classical
  exact Finset.univ.filter (fun i => match i with | none => True | some j => j.val < n)

def hasHit {m : ℕ} (n : ℕ) (a : Option (Fin m) → Bool) : Prop :=
  a none = true ∨ ∃ i : Fin m, i.val < n ∧ a (some i) = true

lemma hitSlots_card {m n : ℕ} (hn : n ≤ m) : (hitSlots m n).card = n + 1 := by
  classical
  let e : Fin n ↪ Option (Fin m) :=
    ⟨fun i => some ⟨i.val, i.isLt.trans_le hn⟩, by
      intro x y h
      have h' : (⟨x.val, x.isLt.trans_le hn⟩ : Fin m) =
          ⟨y.val, y.isLt.trans_le hn⟩ := Option.some.inj h
      exact Fin.ext (congrArg (fun i : Fin m => i.val) h')⟩
  have he : hitSlots m n = insert none (Finset.univ.map e) := by
    apply Finset.ext
    intro x
    cases x with
    | none => simp [hitSlots]
    | some i =>
        have hh : some i ∈ hitSlots m n ↔ i.val < n := by simp [hitSlots]
        rw [hh, Finset.mem_insert]
        simp only [Option.some_ne_none, false_or, Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · intro hi
          exact ⟨⟨i.val, hi⟩, by change some (⟨i.val, hi.trans_le hn⟩ : Fin m) = some i; rfl⟩
        · rintro ⟨j, hj⟩
          have hv' : (⟨j.val, j.isLt.trans_le hn⟩ : Fin m) = i := Option.some.inj hj
          have hv : j.val = i.val := congrArg Fin.val hv'
          exact hv ▸ j.isLt
  rw [he, Finset.card_insert_of_notMem]
  · simp
  · simp [e]

lemma noHit_iff {m n : ℕ} (a : Option (Fin m) → Bool) :
    activeBits (hitSlots m n) a = ∅ ↔ ¬hasHit n a := by
  classical
  rw [← Finset.not_nonempty_iff_eq_empty]
  apply not_congr
  unfold Finset.Nonempty hasHit
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | none => left; simpa [activeBits, hitSlots] using hi
    | some i => exact Or.inr ⟨i, by simpa [activeBits, hitSlots] using hi⟩
  · rintro (h | ⟨i, hi, ha⟩)
    · exact ⟨none, by simp [activeBits, hitSlots, h]⟩
    · exact ⟨some i, by simp [activeBits, hitSlots, hi, ha]⟩

lemma hit_probability {m n : ℕ} (hn : n ≤ m) (p : ℝ) :
    bitExpect p (fun a : Option (Fin m) → Bool =>
      @ite ℝ (hasHit n a) (Classical.propDecidable _) 1 0) =
      1 - (1 - p) ^ (n + 1) := by
  classical
  let g : (Option (Fin m) → Bool) → ℝ :=
    fun a => if activeBits (hitSlots m n) a = ∅ then 1 else 0
  have hg : bitExpect p g = (1 - p) ^ (n + 1) := by
    have he := bernoulli_fiber (hitSlots m n) ∅ (Finset.empty_subset _) p
    simp only [Finset.card_empty, pow_zero, Nat.sub_zero, one_mul, hitSlots_card hn] at he
    unfold bitExpect g
    convert he using 2
    split <;> simp_all
  have hh : (fun a : Option (Fin m) → Bool => if hasHit n a then (1 : ℝ) else 0) =
      fun a => 1 + (-1) * g a := by
    funext a
    by_cases h : hasHit n a <;> simp [g, noHit_iff, h]
  rw [hh, bitExpect_affine, hg, neg_one_mul]
  rfl

def coordRows (q m : ℕ) : Coord q m ≃ Vert q m × (Fin q × Option (Fin m)) where
  toFun
    | .inl (x, j) => (x, (j, none))
    | .inr (x, (j, i)) => (x, (j, some i))
  invFun
    | (x, (j, none)) => .inl (x, j)
    | (x, (j, some i)) => .inr (x, (j, i))
  left_inv
    | .inl (_, _) | .inr (_, (_, _)) => rfl
  right_inv
    | (_, (_, none)) | (_, (_, some _)) => rfl

def rowTest {q m : ℕ} (n : ℕ) (c : Fin q) (a : Fin q × Option (Fin m) → Bool) : Prop :=
  ∀ j : Fin q, c ≠ j → hasHit n (fun i => a (j, i))

lemma row_probability {q m n : ℕ} (hn : n ≤ m) (p : ℝ) (c : Fin q) :
    bitExpect p (fun a : Fin q × Option (Fin m) → Bool =>
      @ite ℝ (rowTest n c a) (Classical.propDecidable _) 1 0) =
      (1 - (1 - p) ^ (n + 1)) ^ (q - 1) := by
  classical
  let g : Fin q → (Option (Fin m) → Bool) → ℝ := fun j a =>
    if c = j ∨ hasHit n a then 1 else 0
  have he : (fun a : Fin q × Option (Fin m) → Bool => if rowTest n c a then (1 : ℝ) else 0) =
      (fun a => ∏ j, g j (fun i => a (j, i))) := by
    funext a
    by_cases h : rowTest n c a
    · rw [ite_eq_left h]
      symm
      apply Finset.prod_eq_one
      intro j _
      by_cases hj : c = j
      · simp [g, hj]
      · simp [g, h j hj]
    · rw [ite_eq_right h]
      have h' : ∃ j : Fin q, c ≠ j ∧ ¬hasHit n (fun i => a (j, i)) := by
        simpa only [rowTest, not_forall, exists_prop] using h
      obtain ⟨j, hj, hno⟩ := h'
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, hj, hno])).symm
  rw [he, bitExpect_prod]
  have hex : ∀ j, bitExpect p (g j) =
      if j = c then 1 else 1 - (1 - p) ^ (n + 1) := by
    intro j
    by_cases hj : j = c
    · subst j
      simpa [g] using bitExpect_one (I := Option (Fin m)) p
    · simpa [g, hj, Ne.symm hj] using hit_probability hn p
  simp_rw [hex]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j = c)
    (fun j => if j = c then 1 else 1 - (1 - p) ^ (n + 1))]
  have hh : (Finset.univ.filter (fun j : Fin q => j ≠ c)).card = q - 1 := by
    rw [show Finset.univ.filter (fun j : Fin q => j ≠ c) = Finset.univ.erase c by ext j; simp,
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
  have hp₁ : (∏ j ∈ Finset.univ.filter (fun j : Fin q => j = c),
      if j = c then (1 : ℝ) else 1 - (1 - p) ^ (n + 1)) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    exact ite_eq_left (Finset.mem_filter.mp hj).2
  rw [hp₁, one_mul, ← hh, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro j hj
  exact ite_eq_right (Finset.mem_filter.mp hj).2

noncomputable def testValue {q m : ℕ} (n : ℕ) (u v : Vert q m → ℝ)
    (a : Coord q m → Bool) (x : Vert q m) : ℝ := by
  classical
  exact if x ∈ streamTest a (fun _ => n) then u x else v x

lemma stream_test_product {q m n : ℕ} (hn : n ≤ m) (p : ℝ)
    (u v : Vert q m → ℝ) :
    bitExpect p (fun a => ∏ x, testValue n u v a x) =
    ∏ x : Vert q m, (v x + (u x - v x) * (1 - (1 - p) ^ (n + 1)) ^ (q - 1)) := by
  classical
  let g : Vert q m → (Fin q × Option (Fin m) → Bool) → ℝ := fun x a =>
    v x + (u x - v x) * (if rowTest n x.1 a then 1 else 0)
  rw [bitExpect_reindex p (coordRows q m)]
  have hh : (fun a : Vert q m × (Fin q × Option (Fin m)) → Bool =>
      ∏ x, testValue n u v (a ∘ coordRows q m) x) =
      fun a => ∏ x, g x (fun i => a (x, i)) := by
    funext a
    apply Finset.prod_congr rfl
    intro x _
    have he : x ∈ streamTest (a ∘ coordRows q m) (fun _ => n) ↔
        rowTest n x.1 (fun i => a (x, i)) := Iff.rfl
    simp only [testValue, he, g]
    split <;> ring
  rw [hh, bitExpect_prod]
  apply Finset.prod_congr rfl
  intro x _
  rw [show g x = (fun a => v x + (u x - v x) * (if rowTest n x.1 a then 1 else 0)) by rfl,
    bitExpect_affine, row_probability hn]

lemma stream_test_pgf {q m n : ℕ} (hn : n ≤ m) (p z : ℝ) :
    bitExpect p (fun a : Coord q m → Bool =>
      z ^ outsideCount (streamTest a (fun _ => n))) =
      (z + (1 - z) * (1 - (1 - p) ^ (n + 1)) ^ (q - 1)) ^ (q * m) := by
  classical
  have he : (fun a : Coord q m → Bool => z ^ outsideCount (streamTest a (fun _ => n))) =
      fun a => ∏ x, testValue n (fun _ => 1) (fun _ => z) a x := by
    funext a
    unfold outsideCount
    rw [← Finset.prod_const, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro x _
    unfold testValue
    by_cases h : x ∈ streamTest a (fun _ => n) <;> simp [h]
  rw [he, stream_test_product hn, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

open Filter
open scoped Topology

lemma log_error_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * |x| ^ 2 := by
  have hx' : |x| < 1 := by linarith
  have h := Real.abs_log_sub_add_sum_range_le hx' 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, Nat.reduceAdd] at h
  rw [add_comm] at h
  apply h.trans
  apply (div_le_iff₀ (by linarith : 0 < 1 - |x|)).mpr
  nlinarith [mul_nonneg (sq_nonneg |x|) (show 0 ≤ 1 - 2 * |x| by linarith)]

lemma tendsto_log_error {u : ℕ → ℝ} {n : ℕ → ℕ}
    (hu : Tendsto u atTop (𝓝 0))
    (hsq : Tendsto (fun m => (n m : ℝ) * |u m| ^ 2) atTop (𝓝 0)) :
    Tendsto (fun m => (n m : ℝ) * (Real.log (1 - u m) + u m)) atTop (𝓝 0) := by
  have hb : Tendsto (fun m => 2 * ((n m : ℝ) * |u m| ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsq.const_mul 2
  have hsmall : ∀ᶠ m in atTop, |u m| ≤ 1 / 2 :=
    ((show Tendsto (fun m => |u m|) atTop (𝓝 0) from by simpa using hu.abs).eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h => h.le
  have he : ∀ᶠ m in atTop,
      |(n m : ℝ) * (Real.log (1 - u m) + u m)| ≤ 2 * ((n m : ℝ) * |u m| ^ 2) := by
    filter_upwards [hsmall] with m hm
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (log_error_half hm) (Nat.cast_nonneg _)
  have hneg : Tendsto (fun m => -(2 * ((n m : ℝ) * |u m| ^ 2))) atTop (𝓝 0) := by
    simpa only [neg_zero] using hb.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hb
    (he.mono fun _ h => (abs_le.mp h).1) (he.mono fun _ h => (abs_le.mp h).2)

lemma tendsto_rare_miss {p : ℕ → ℝ} {n : ℕ → ℕ} {c : ℝ}
    (hp : Tendsto p atTop (𝓝 0))
    (hsq : Tendsto (fun m => (n m : ℝ) * |p m| ^ 2) atTop (𝓝 0))
    (hcenter : Tendsto (fun m : ℕ => (n m : ℝ) * p m - Real.log (m : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ => (m : ℝ) * (1 - p m) ^ n m) atTop (𝓝 (Real.exp (-c))) := by
  have hl := hcenter.neg.add (tendsto_log_error hp hsq)
  rw [add_zero] at hl
  have he := Real.continuous_exp.continuousAt.tendsto.comp hl
  apply he.congr'
  have hm : ∀ᶠ m : ℕ in atTop, 0 < m := eventually_gt_atTop 0
  have hp' : ∀ᶠ m : ℕ in atTop, p m < 1 := hp.eventually_lt_const zero_lt_one
  filter_upwards [hm, hp'] with m hm hpm
  change Real.exp (-((n m : ℝ) * p m - Real.log (m : ℝ)) +
    (n m : ℝ) * (Real.log (1 - p m) + p m)) = _
  rw [show -((n m : ℝ) * p m - Real.log (m : ℝ)) +
      (n m : ℝ) * (Real.log (1 - p m) + p m) =
      Real.log (m : ℝ) + n m * Real.log (1 - p m) by ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hm),
    Real.exp_log (sub_pos.mpr hpm)]

lemma tendsto_binomial_power {u : ℕ → ℝ} {n : ℕ → ℕ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 0))
    (hlin : Tendsto (fun m => (n m : ℝ) * u m) atTop (𝓝 a)) :
    Tendsto (fun m => (1 - u m) ^ n m) atTop (𝓝 (Real.exp (-a))) := by
  have hsq : Tendsto (fun m => (n m : ℝ) * |u m| ^ 2) atTop (𝓝 0) := by
    have hh := hlin.abs.mul hu.abs
    simp only [abs_zero, mul_zero] at hh
    apply hh.congr'
    filter_upwards [] with m
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_two, mul_assoc]
  have he := (Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_log_error hu hsq).sub hlin))
  rw [zero_sub] at he
  apply he.congr'
  filter_upwards [hu.eventually_lt_const zero_lt_one] with m hm
  change Real.exp ((n m : ℝ) * (Real.log (1 - u m) + u m) - (n m : ℝ) * u m) = _
  rw [show (n m : ℝ) * (Real.log (1 - u m) + u m) - (n m : ℝ) * u m =
    n m * Real.log (1 - u m) by ring, Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hm)]

noncomputable def testInd {q m : ℕ} (n : ℕ) (a : Coord q m → Bool) (x : Vert q m) : ℝ :=
  testValue n (fun _ => 1) (fun _ => 0) a x

def rowRate (q n : ℕ) (p : ℝ) : ℝ :=
  (1 - (1 - p) ^ (n + 1)) ^ (q - 1)

lemma testInd_prod {q m n : ℕ} (hn : n ≤ m) (p : ℝ) (s : Finset (Vert q m)) :
    bitExpect p (fun a => ∏ x ∈ s, testInd n a x) = rowRate q n p ^ s.card := by
  classical
  let v : Vert q m → ℝ := fun x => if x ∈ s then 0 else 1
  have he : (fun a => ∏ x ∈ s, testInd n a x) =
      fun a => ∏ x, testValue n (fun _ => 1) v a x := by
    funext a
    rw [show s = Finset.univ.filter (fun x => x ∈ s) by ext x; simp, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro x _
    by_cases hx : x ∈ s <;> by_cases ht : x ∈ streamTest a (fun _ => n) <;>
      simp [testInd, testValue, v, hx, ht]
  rw [he, stream_test_product hn]
  unfold rowRate
  rw [← Finset.prod_const, show s = Finset.univ.filter (fun x => x ∈ s) by ext x; simp,
    Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro x _
  by_cases hx : x ∈ s <;> simp [v, hx]

lemma testInd_mean {q m n : ℕ} (hn : n ≤ m) (p : ℝ) (x : Vert q m) :
    bitExpect p (fun a => testInd n a x) = rowRate q n p := by
  simpa only [Finset.prod_singleton, Finset.card_singleton, pow_one] using
    testInd_prod hn p {x}

lemma testInd_mul_mean {q m n : ℕ} (hn : n ≤ m) (p : ℝ) {x y : Vert q m} (hxy : x ≠ y) :
    bitExpect p (fun a => testInd n a x * testInd n a y) = rowRate q n p ^ 2 := by
  simpa only [Finset.prod_pair hxy, Finset.card_pair hxy] using
    testInd_prod hn p {x, y}

lemma testInd_square {q m : ℕ} (n : ℕ) (a : Coord q m → Bool) (x : Vert q m) :
    testInd n a x * testInd n a x = testInd n a x := by
  by_cases hx : x ∈ streamTest a (fun _ => n) <;> simp [testInd, testValue, hx]

lemma bitExpect_add {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ)
    (f g : (I → Bool) → ℝ) :
    bitExpect p (fun a => f a + g a) = bitExpect p f + bitExpect p g := by
  simp only [bitExpect, mul_add, Finset.sum_add_distrib]

lemma bitExpect_sum {I J : Type*} [Fintype I] [DecidableEq I] (p : ℝ) (s : Finset J)
    (f : J → (I → Bool) → ℝ) :
    bitExpect p (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, bitExpect p (f j) := by
  simp only [bitExpect, Finset.mul_sum]
  exact Finset.sum_comm

lemma testInd_centered_mul {q m n : ℕ} (hn : n ≤ m) (p : ℝ) (x y : Vert q m) :
    bitExpect p (fun a => (testInd n a x - rowRate q n p) *
      (testInd n a y - rowRate q n p)) =
      if x = y then rowRate q n p * (1 - rowRate q n p) else 0 := by
  let t := rowRate q n p
  have he : (fun a => (testInd n a x - t) * (testInd n a y - t)) =
      fun a => testInd n a x * testInd n a y +
        (t ^ 2 + (-t) * testInd n a x) + (0 + (-t) * testInd n a y) := by
    funext a
    ring
  change bitExpect p (fun a => (testInd n a x - t) * (testInd n a y - t)) = _
  rw [he, bitExpect_add, bitExpect_add, bitExpect_affine, bitExpect_affine,
    testInd_mean hn p x, testInd_mean hn p y]
  by_cases hxy : x = y
  · subst y
    simp only [testInd_square, testInd_mean hn p x, ite_true]
    dsimp [t]
    ring
  · rw [testInd_mul_mean hn p hxy, ite_eq_right hxy]
    dsimp [t]
    ring

lemma classCount_sum_testInd {q m : ℕ} (n : ℕ) (a : Coord q m → Bool) (j : Fin q) :
    (classCount (streamTest a (fun _ => n)) j : ℝ) = ∑ i : Fin m, testInd n a (j, i) := by
  classical
  have h : (∑ i ∈ Finset.univ.filter (fun i : Fin m => (j, i) ∈ streamTest a (fun _ => n)),
        (1 : ℝ)) = (classCount (streamTest a (fun _ => n)) j : ℝ) := by simp [classCount]
  rw [← h, Finset.sum_filter]
  rfl

lemma classCount_variance {q m n : ℕ} (hn : n ≤ m) (p : ℝ) (j : Fin q) :
    bitExpect p (fun a : Coord q m → Bool =>
      ((classCount (streamTest a (fun _ => n)) j : ℝ) - m * rowRate q n p) ^ 2) =
      m * (rowRate q n p * (1 - rowRate q n p)) := by
  let t := rowRate q n p
  have he : ∀ a : Coord q m → Bool,
      (classCount (streamTest a (fun _ => n)) j : ℝ) - m * t =
      ∑ i : Fin m, (testInd n a (j, i) - t) := by
    intro a
    rw [Finset.sum_sub_distrib, classCount_sum_testInd]
    simp
  change bitExpect p (fun a : Coord q m → Bool =>
    ((classCount (streamTest a (fun _ => n)) j : ℝ) - m * t) ^ 2) = _
  simp_rw [he, pow_two, Finset.sum_mul, Finset.mul_sum, bitExpect_sum]
  change (∑ i : Fin m, ∑ k : Fin m, bitExpect p (fun a : Coord q m → Bool =>
    (testInd n a (j, i) - rowRate q n p) * (testInd n a (j, k) - rowRate q n p))) = _
  simp_rw [testInd_centered_mul hn]
  simp

noncomputable def eventInd (P : Prop) : ℝ :=
  @ite ℝ P (Classical.propDecidable P) 1 0

noncomputable def bitProb {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ)
    (P : (I → Bool) → Prop) : ℝ :=
  bitExpect p (fun a => eventInd (P a))

lemma eventInd_nonneg (P : Prop) : 0 ≤ eventInd P := by
  classical
  by_cases h : P <;> simp [eventInd, h]

lemma bitProb_nonneg {I : Type*} [Fintype I] [DecidableEq I] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (P : (I → Bool) → Prop) :
    0 ≤ bitProb p P := by
  have h := bitExpect_mono hp hp' (fun a => eventInd_nonneg (P a))
  simpa [bitExpect, bitProb] using h

lemma bitProb_mono {I : Type*} [Fintype I] [DecidableEq I] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) {P Q : (I → Bool) → Prop} (h : ∀ a, P a → Q a) :
    bitProb p P ≤ bitProb p Q := by
  apply bitExpect_mono hp hp'
  intro a
  by_cases ha : P a
  · simp [eventInd, ha, h a ha]
  · simpa [eventInd, ha] using eventInd_nonneg (Q a)

lemma bitProb_union {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (P : J → (I → Bool) → Prop) :
    bitProb p (fun a => ∃ j, P j a) ≤ ∑ j, bitProb p (P j) := by
  rw [show (∑ j, bitProb p (P j)) =
    bitExpect p (fun a => ∑ j, eventInd (P j a)) by exact (bitExpect_sum p _ _).symm]
  apply bitExpect_mono hp hp'
  intro a
  by_cases h : ∃ j, P j a
  · obtain ⟨j, hj⟩ := h
    have hs := Finset.single_le_sum (f := fun j => eventInd (P j a))
      (fun k _ => eventInd_nonneg (P k a)) (Finset.mem_univ j)
    simpa [eventInd, hj, show ∃ j, P j a from ⟨j, hj⟩] using hs
  · simpa only [eventInd, ite_eq_right h] using Finset.sum_nonneg
      (s := (Finset.univ : Finset J)) (fun j _ => eventInd_nonneg (P j a))

lemma classCount_tail {q m n : ℕ} (hn : n ≤ m) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (j : Fin q) {e : ℝ} (he : 0 < e) :
    bitProb p (fun a : Coord q m → Bool =>
      e ≤ |(classCount (streamTest a (fun _ => n)) j : ℝ) - m * rowRate q n p|) ≤
      m * (rowRate q n p * (1 - rowRate q n p)) / e ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
  rw [mul_comm, ← classCount_variance hn p j]
  have heq := bitExpect_affine p 0 (e ^ 2) (fun a : Coord q m → Bool =>
    eventInd (e ≤ |(classCount (streamTest a (fun _ => n)) j : ℝ) - m * rowRate q n p|))
  simp only [zero_add] at heq
  rw [bitProb, ← heq]
  apply bitExpect_mono hp hp'
  intro a
  let y := (classCount (streamTest a (fun _ => n)) j : ℝ) - m * rowRate q n p
  change e ^ 2 * eventInd (e ≤ |y|) ≤ y ^ 2
  by_cases hy : e ≤ |y|
  · simpa only [eventInd, ite_eq_left hy, mul_one, sq_abs] using pow_le_pow_left₀ he.le hy 2
  · simp [eventInd, hy, sq_nonneg]

lemma bitExpect_sub {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ)
    (f g : (I → Bool) → ℝ) :
    bitExpect p (fun a => f a - g a) = bitExpect p f - bitExpect p g := by
  simp only [bitExpect, mul_sub, Finset.sum_sub_distrib]

def bracketBad {q m : ℕ} (h : ℕ) (lower upper : ℕ → ℕ) (a : Coord q m → Bool) : Prop :=
  ¬∀ k < h, ∀ j : Fin q,
    lower (k + 1) ≤ classCount (streamTest a (fun _ => lower k)) j ∧
    classCount (streamTest a (fun _ => upper k)) j ≤ upper (k + 1)

lemma stream_pgf_bracket {q m h : ℕ} {p z : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (lower upper : ℕ → ℕ) (l₀ : lower 0 = 0) :
    (bitExpect p (fun a : Coord q m → Bool => z ^ outsideCount
      (streamTest a (fun _ => lower h))) - bitProb (I := Coord q m) p (bracketBad h lower upper)) ≤
    bitExpect p (fun a : Coord q m → Bool => z ^ inactive (timeOf (streamEligible a) (h + 1))) ∧
    bitExpect p (fun a : Coord q m → Bool => z ^ inactive (timeOf (streamEligible a) (h + 1))) ≤
    (bitExpect p (fun a : Coord q m → Bool => z ^ outsideCount
      (streamTest a (fun _ => upper h))) + bitProb (I := Coord q m) p (bracketBad h lower upper)) := by
  have hpow {i j : ℕ} (hij : i ≤ j) : z ^ j ≤ z ^ i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hz _) (pow_le_one₀ hz hz')
  have hex (a : Coord q m → Bool) :
      (z ^ outsideCount (streamTest a (fun _ => lower h)) -
        eventInd (bracketBad h lower upper a) ≤ z ^ inactive (timeOf (streamEligible a) (h + 1))) ∧
      (z ^ inactive (timeOf (streamEligible a) (h + 1)) ≤
        z ^ outsideCount (streamTest a (fun _ => upper h)) +
          eventInd (bracketBad h lower upper a)) := by
    by_cases hbad : bracketBad h lower upper a
    · have hu (k : ℕ) : z ^ k ≤ 1 := pow_le_one₀ hz hz'
      have hl (k : ℕ) : 0 ≤ z ^ k := pow_nonneg hz _
      simp only [eventInd, ite_eq_left hbad]
      constructor <;> linarith [hu (outsideCount (streamTest a (fun _ => lower h))),
        hl (inactive (timeOf (streamEligible a) (h + 1))),
        hu (inactive (timeOf (streamEligible a) (h + 1))),
        hl (outsideCount (streamTest a (fun _ => upper h)))]
    · have hh := stream_fail_bracket (a := a) (lower := fun k _ => lower k)
        (upper := fun k _ => upper k) (fun _ => l₀)
        (show ∀ k < h, ∀ j : Fin q, _ from not_not.mp hbad)
      simp only [eventInd, ite_eq_right hbad, sub_zero, add_zero]
      exact ⟨hpow hh.2, hpow hh.1⟩
  constructor
  · rw [bitProb, ← bitExpect_sub]
    exact bitExpect_mono hp hp' (fun a => (hex a).1)
  · rw [bitProb, ← bitExpect_add]
    exact bitExpect_mono hp hp' (fun a => (hex a).2)

lemma one_sub_pow_eq_geom (r : ℕ) (u : ℝ) :
    1 - (1 - u) ^ r = u * ∑ j ∈ Finset.range r, (1 - u) ^ j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]
    ring

lemma tendsto_test_pgf {q : ℕ} {p : ℕ → ℝ} {n : ℕ → ℕ} {c z : ℝ}
    (hp : Tendsto p atTop (𝓝 0))
    (hsq : Tendsto (fun m => ((n m + 1 : ℕ) : ℝ) * |p m| ^ 2) atTop (𝓝 0))
    (hcenter : Tendsto (fun m : ℕ =>
      ((n m + 1 : ℕ) : ℝ) * p m - Real.log (m : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ => (z + (1 - z) * rowRate q (n m) (p m)) ^ (q * m))
      atTop (𝓝 (Real.exp ((q : ℝ) * ((q - 1 : ℕ) : ℝ) * Real.exp (-c) * (z - 1)))) := by
  let u : ℕ → ℝ := fun m => (1 - p m) ^ (n m + 1)
  have hm : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hmu : Tendsto (fun m : ℕ => (m : ℝ) * u m) atTop (𝓝 (Real.exp (-c))) :=
    tendsto_rare_miss hp hsq hcenter
  have hu : Tendsto u atTop (𝓝 0) := by
    apply (hmu.div_atTop hm).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    show (m : ℝ) * u m / (m : ℝ) = u m
    rw [mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  let v : ℕ → ℝ := fun m => (1 - z) * (1 - (1 - u m) ^ (q - 1))
  have hv : Tendsto v atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hu).pow (q - 1))
    simpa [v] using ht.const_mul (1 - z)
  have hgeom : Tendsto (fun m : ℕ => ∑ j ∈ Finset.range (q - 1), (1 - u m) ^ j)
      atTop (𝓝 ((q - 1 : ℕ) : ℝ)) := by
    have hf : ∀ j ∈ Finset.range (q - 1),
        Tendsto (fun m : ℕ => (1 - u m) ^ j) atTop (𝓝 (1 : ℝ)) := by
      intro j _
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hu).pow j
    simpa using tendsto_finsetSum (Finset.range (q - 1)) hf
  have hv' : Tendsto (fun m : ℕ => ((q * m : ℕ) : ℝ) * v m)
      atTop (𝓝 ((q : ℝ) * (1 - z) * (Real.exp (-c) * ((q - 1 : ℕ) : ℝ)))) := by
    apply ((hmu.mul hgeom).const_mul ((q : ℝ) * (1 - z))).congr'
    filter_upwards [] with m
    change (q : ℝ) * (1 - z) * ((m : ℝ) * u m *
      (∑ j ∈ Finset.range (q - 1), (1 - u m) ^ j)) =
      ((q * m : ℕ) : ℝ) * ((1 - z) * (1 - (1 - u m) ^ (q - 1)))
    rw [one_sub_pow_eq_geom (q - 1) (u m), Nat.cast_mul]
    ring
  have h := tendsto_binomial_power (n := fun m => q * m) hv hv'
  rw [show -((q : ℝ) * (1 - z) * (Real.exp (-c) * ((q - 1 : ℕ) : ℝ))) =
    (q : ℝ) * ((q - 1 : ℕ) : ℝ) * Real.exp (-c) * (z - 1) by ring] at h
  apply h.congr'
  filter_upwards [] with m
  congr 1
  dsimp [v, rowRate, u]
  ring

lemma hitRate_bounds {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    0 ≤ 1 - (1 - p) ^ n ∧
    1 - (1 - p) ^ n ≤ (n : ℝ) * p ∧
    (n : ℝ) * p - (1 - (1 - p) ^ n) ≤ ((n : ℝ) * p) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let H := 1 - (1 - p) ^ n
    have he : 1 - (1 - p) ^ (n + 1) = H + p - p * H := by
      rw [pow_succ]
      dsimp [H]
      ring
    have hz : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
    have hprod : p * H ≤ p * ((n : ℝ) * p) := mul_le_mul_of_nonneg_left ih.2.1 hp
    refine ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp') (sub_le_self _ hp)), ?_, ?_⟩
    · rw [he, Nat.cast_succ]
      nlinarith [ih.2.1, mul_nonneg hp ih.1]
    · rw [he, Nat.cast_succ]
      nlinarith [ih.2.2, sq_nonneg p, mul_nonneg hp hz]

lemma pow_error_two {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) (r : ℕ) :
    |x ^ r - 1| ≤ (r : ℝ) * 2 ^ r * |x - 1| := by
  have he : x ^ r - 1 = (x - 1) * ∑ j ∈ Finset.range r, x ^ j := by
    have h := one_sub_pow_eq_geom r (1 - x)
    rw [sub_sub_cancel] at h
    linarith
  have hsum : (∑ j ∈ Finset.range r, x ^ j) ≤ (r : ℝ) * 2 ^ r := by
    calc
      _ ≤ ∑ _j ∈ Finset.range r, (2 : ℝ) ^ r := by
        apply Finset.sum_le_sum
        intro j hj
        exact (pow_le_pow_left₀ hx hx' j).trans
          (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj).le)
      _ = _ := by simp
  rw [he, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun j _ => pow_nonneg hx j), mul_comm]
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

def stepSum (r t : ℕ) : ℕ :=
  (Finset.range t).sum (fun j => r ^ j)

lemma stepSum_succ (r t : ℕ) : stepSum r (t + 1) = 1 + r * stepSum r t := by
  unfold stepSum
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [pow_succ, mul_comm])

lemma stepSum_strict {r : ℕ} (hr : 0 < r) : StrictMono (stepSum r) := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold stepSum
  rw [Finset.sum_range_succ]
  exact Nat.lt_add_of_pos_right (pow_pos hr _)

lemma stepSum_one (r : ℕ) : stepSum r 1 = 1 := by
  simp [stepSum]

lemma rowRate_nonneg_le_one {q n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ rowRate q n p ∧ rowRate q n p ≤ 1 := by
  have h₁ : 0 ≤ 1 - p := sub_nonneg.mpr hp'
  have h₂ : 1 - p ≤ 1 := sub_le_self _ hp
  have h₃ := pow_nonneg h₁ (n + 1)
  have h₄ : (1 - p) ^ (n + 1) ≤ 1 := pow_le_one₀ h₁ h₂
  exact ⟨pow_nonneg (sub_nonneg.mpr h₄) _, pow_le_one₀ (sub_nonneg.mpr h₄) (sub_le_self _ h₃)⟩

lemma rowRate_near {q m n : ℕ} {p A δ : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hA : 0 < A) (hδ' : δ ≤ 1 / 2)
    (hn : |((n + 1 : ℕ) : ℝ) - A| ≤ 2 * A * δ) (hpA : p * A ≤ δ / 4) :
    |(m : ℝ) * rowRate q n p - ((m : ℝ) * p ^ (q - 1)) * A ^ (q - 1)| ≤
      (3 * ((q - 1 : ℕ) : ℝ) * 2 ^ (q - 1)) * δ *
        (((m : ℝ) * p ^ (q - 1)) * A ^ (q - 1)) := by
  let N : ℝ := (n + 1 : ℕ)
  let H := 1 - (1 - p) ^ (n + 1)
  let x := H / (p * A)
  have hpa : 0 < p * A := mul_pos hp hA
  have hN : N ≤ 2 * A := by
    nlinarith [(abs_le.mp hn).2, mul_nonneg hA.le (show 0 ≤ 1 - 2 * δ by linarith)]
  obtain ⟨hh₀, hh₁, hh₂⟩ := hitRate_bounds hp.le hp' (n + 1)
  change 0 ≤ H at hh₀
  change H ≤ N * p at hh₁
  change N * p - H ≤ (N * p) ^ 2 at hh₂
  have hNP : N * p ≤ 2 * (p * A) := by
    nlinarith [mul_le_mul_of_nonneg_right hN hp.le]
  have hx : 0 ≤ x := div_nonneg hh₀ hpa.le
  have hx' : x ≤ 2 := (div_le_iff₀ hpa).mpr (hh₁.trans hNP)
  have he₁ : |H - N * p| ≤ (N * p) ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hh₁)]
    linarith
  have he₂ : |N * p - p * A| ≤ 2 * (p * A) * δ := by
    rw [show N * p - p * A = p * (N - A) by ring, abs_mul, abs_of_nonneg hp.le]
    nlinarith [mul_le_mul_of_nonneg_left hn hp.le]
  have he₃ : (N * p) ^ 2 ≤ (p * A) * δ := by
    have h := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg (n + 1)) hp.le) hNP 2
    nlinarith [mul_le_mul_of_nonneg_left hpA hpa.le]
  have he : |x - 1| ≤ 3 * δ := by
    rw [show x - 1 = (H - p * A) / (p * A) by dsimp [x]; field_simp,
      abs_div, abs_of_pos hpa]
    apply (div_le_iff₀ hpa).mpr
    have h := abs_sub_le H (N * p) (p * A)
    nlinarith
  let B := (m : ℝ) * p ^ (q - 1) * A ^ (q - 1)
  have hB : 0 ≤ B := by positivity
  have hfact : (m : ℝ) * rowRate q n p - B = B * (x ^ (q - 1) - 1) := by
    have hxH : p * A * x = H := by dsimp [x]; field_simp
    have hpow := congrArg (fun z : ℝ => z ^ (q - 1)) hxH
    rw [mul_pow, mul_pow] at hpow
    change (m : ℝ) * H ^ (q - 1) - B = _
    rw [← hpow]
    dsimp [B]
    ring
  change |(m : ℝ) * rowRate q n p - B| ≤ _ * B
  rw [hfact, abs_mul, abs_of_nonneg hB]
  calc
    _ ≤ B * (((q - 1 : ℕ) : ℝ) * 2 ^ (q - 1) * |x - 1|) :=
      mul_le_mul_of_nonneg_left (pow_error_two hx hx' _) hB
    _ ≤ B * (((q - 1 : ℕ) : ℝ) * 2 ^ (q - 1) * (3 * δ)) := by
      gcongr
    _ = _ := by ring

def center (q m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((m : ℝ) * p ^ (q - 1)) ^ stepSum (q - 1) k

lemma center_succ (q m k : ℕ) (p : ℝ) :
    center q m p (k + 1) = ((m : ℝ) * p ^ (q - 1)) * center q m p k ^ (q - 1) := by
  simp only [center, stepSum_succ, pow_add, pow_one, ← pow_mul]
  rw [Nat.mul_comm (q - 1)]

noncomputable def width (h k : ℕ) (T : ℝ) : ℝ := 1 / T ^ (h + 1 - k)

noncomputable def roundWindow (hi : Bool) (A δ : ℝ) : ℕ :=
  if hi then ⌈A + A * δ⌉₊ else ⌊A - A * δ⌋₊

noncomputable def window (q m h : ℕ) (p T : ℝ) (hi : Bool) (k : ℕ) : ℕ :=
  if k = 0 then 0 else roundWindow hi (center q m p k) (width h k T)

lemma roundWindow_bounds {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    (roundWindow false A δ : ℝ) ≤ A - A * δ ∧
    A + A * δ ≤ (roundWindow true A δ : ℝ) ∧
    ∀ hi, |((roundWindow hi A δ + 1 : ℕ) : ℝ) - A| ≤ A * δ + 2 := by
  have hprod : 0 ≤ A * δ := mul_nonneg hA hδ
  have hl : 0 ≤ A - A * δ := sub_nonneg.mpr (mul_le_of_le_one_right hA hδ')
  have hu : 0 ≤ A + A * δ := add_nonneg hA hprod
  simp only [roundWindow, Bool.false_eq_true, ite_false, ite_true]
  refine ⟨Nat.floor_le hl, Nat.le_ceil _, ?_⟩
  intro hi
  cases hi
  · simp only [Bool.false_eq_true, ite_false, Nat.cast_add, Nat.cast_one, abs_le]
    constructor <;> linarith [Nat.floor_le hl, Nat.lt_floor_add_one (A - A * δ)]
  · simp only [ite_true, Nat.cast_add, Nat.cast_one, abs_le]
    constructor <;> linarith [Nat.le_ceil (A + A * δ), Nat.ceil_lt_add_one hu]

lemma width_pos {h k : ℕ} {T : ℝ} (hT : 0 < T) : 0 < width h k T := by
  unfold width
  positivity

lemma width_le_half {h k : ℕ} {T : ℝ} (hT : 2 ≤ T) (hk : k ≤ h) :
    width h k T ≤ 1 / 2 := by
  have hT' : 1 ≤ T := by linarith
  have he : 1 ≤ h + 1 - k := by omega
  have hh : 2 ≤ T ^ (h + 1 - k) := by
    calc
      2 ≤ T := hT
      _ = T ^ (1 : ℕ) := (pow_one T).symm
      _ ≤ _ := pow_le_pow_right₀ hT' he
  unfold width
  exact one_div_le_one_div_of_le (by norm_num) hh

lemma width_step {h k : ℕ} {T : ℝ} (hT : 0 < T) (hk : k < h) :
    width h k T * T = width h (k + 1) T := by
  unfold width
  rw [show h + 1 - k = h + 1 - (k + 1) + 1 by omega, pow_succ]
  field_simp

lemma center_lower {q m h k j : ℕ} {p T : ℝ} (hq : 2 ≤ q) (hT : 1 ≤ T)
    (hb : T ^ (4 * (h + 1)) ≤ (m : ℝ) * p ^ (q - 1)) (hk : 1 ≤ k)
    (hj : j ≤ 4 * (h + 1)) :
    T ^ j ≤ center q m p k := by
  let b := (m : ℝ) * p ^ (q - 1)
  have hb' : 1 ≤ b := (one_le_pow₀ hT).trans hb
  have hs : 1 ≤ stepSum (q - 1) k := by
    rw [← stepSum_one (q - 1)]
    exact (stepSum_strict (by omega)).monotone hk
  calc
    T ^ j ≤ T ^ (4 * (h + 1)) := pow_le_pow_right₀ hT hj
    _ ≤ b := hb
    _ = b ^ (1 : ℕ) := (pow_one b).symm
    _ ≤ center q m p k := pow_le_pow_right₀ hb' hs

lemma center_upper {q m h k : ℕ} {p T L : ℝ} (hq : 2 ≤ q) (hT : 4 ≤ T)
    (hb : T ^ (4 * (h + 1)) ≤ (m : ℝ) * p ^ (q - 1))
    (hp : 0 < p) (hp' : p ≤ 1) (hk : k ≤ h)
    (hL : p * center q m p h = L) (hL' : L ≤ 2 * T) :
    center q m p k ≤ (m : ℝ) / 4 := by
  let b := (m : ℝ) * p ^ (q - 1)
  have hT' : 1 ≤ T := by linarith
  have hb' : 1 ≤ b := (one_le_pow₀ hT').trans hb
  have hs : stepSum (q - 1) k ≤ stepSum (q - 1) h :=
    (stepSum_strict (by omega)).monotone hk
  have hcent : center q m p k ≤ center q m p h := pow_le_pow_right₀ hb' hs
  apply hcent.trans
  have hpow : p ^ (q - 1) ≤ p := by
    have he : q - 1 = 1 + (q - 2) := by omega
    rw [he, pow_add, pow_one]
    exact mul_le_of_le_one_right hp.le (pow_le_one₀ hp.le hp')
  have hmp : b ≤ (m : ℝ) * p := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hb₃ : T ^ 3 ≤ b := (pow_le_pow_right₀ hT' (by omega)).trans hb
  have hTb : 8 * T ≤ b := by
    apply le_trans _ hb₃
    nlinarith [mul_nonneg (show 0 ≤ T - 4 by linarith) (sq_nonneg T), sq_nonneg (T - 4)]
  have h₄ : 4 * (p * center q m p h) ≤ (m : ℝ) * p := by
    rw [hL]
    linarith
  apply le_of_mul_le_mul_left (a := p) _ hp
  linarith

lemma sparse_center {q m h k : ℕ} {p T L : ℝ} (hq : 2 ≤ q) (hT : 4 ≤ T)
    (hb : T ^ (4 * (h + 1)) ≤ (m : ℝ) * p ^ (q - 1))
    (hp : 0 < p) (hk : k < h) (hL : p * center q m p h = L) (hL' : L ≤ 2 * T) :
    p * center q m p k ≤ width h k T / 4 := by
  let b := (m : ℝ) * p ^ (q - 1)
  have hT' : 1 ≤ T := by linarith
  have hb' : 1 ≤ b := (one_le_pow₀ hT').trans hb
  have he : 1 + stepSum (q - 1) k ≤ stepSum (q - 1) h := by
    have ht := stepSum_strict (show 0 < q - 1 by omega) hk
    omega
  have hc : b * center q m p k ≤ center q m p h := by
    calc
      _ = b ^ (1 + stepSum (q - 1) k) := by rw [pow_add, pow_one]; rfl
      _ ≤ _ := pow_le_pow_right₀ hb' he
  have hcent : b * (p * center q m p k) ≤ 2 * T := by
    calc
      _ = p * (b * center q m p k) := by ring
      _ ≤ p * center q m p h := mul_le_mul_of_nonneg_left hc hp.le
      _ ≤ 2 * T := hL ▸ hL'
  let j := h + 1 - k
  have hb'': T ^ j * (8 * T) ≤ b := by
    calc
      _ ≤ T ^ j * T ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
        nlinarith [mul_nonneg (show 0 ≤ T - 4 by linarith) (sq_nonneg T), sq_nonneg (T - 4)]
      _ = T ^ (j + 3) := (pow_add T _ _).symm
      _ ≤ T ^ (4 * (h + 1)) := pow_le_pow_right₀ hT' (by dsimp [j]; omega)
      _ ≤ b := hb
  have hcp : 0 ≤ p * center q m p k := mul_nonneg hp.le (pow_nonneg (by linarith) _)
  have h := (mul_le_mul_of_nonneg_right hb'' hcp).trans hcent
  have hT₀ : 0 < T := by linarith
  have hpow : 0 < T ^ j := pow_pos hT₀ _
  change p * center q m p k ≤ (1 / T ^ j) / 4
  calc
    _ ≤ 1 / (T ^ j * 4) := (le_div_iff₀ (by positivity)).mpr (by
      apply le_of_mul_le_mul_left (a := 2 * T) _ (by positivity)
      nlinarith [h])
    _ = _ := by field_simp

lemma center_pos {q m h k : ℕ} {p T : ℝ} (hq : 2 ≤ q) (hT : 1 ≤ T)
    (hb : T ^ (4 * (h + 1)) ≤ (m : ℝ) * p ^ (q - 1)) (hk : 0 < k) :
    0 < center q m p k :=
  (show (0 : ℝ) < T ^ 0 by simp).trans_le
    (center_lower hq hT hb hk (Nat.zero_le _))

lemma window_le_m {q m h k : ℕ} {p T L : ℝ} (hq : 2 ≤ q) (hm : 2 ≤ m) (hT : 4 ≤ T)
    (hb : T ^ (4 * (h + 1)) ≤ (m : ℝ) * p ^ (q - 1))
    (hp : 0 < p) (hp' : p ≤ 1) (hk : k ≤ h)
    (hL : p * center q m p h = L) (hL' : L ≤ 2 * T) (hi : Bool) :
    window q m h p T hi k ≤ m := by
  by_cases h₀ : k = 0
  · simp [window, h₀]
  have hT' : 1 ≤ T := by linarith
  have hA := center_pos hq hT' hb (Nat.pos_of_ne_zero h₀)
  have hA' := center_upper hq hT hb hp hp' hk hL hL'
  have hδ := width_pos (h := h) (k := k) (by linarith : 0 < T)
  have hδ' := width_le_half (by linarith : 2 ≤ T) hk
  have hwin := (roundWindow_bounds hA.le hδ.le (hδ'.trans (by norm_num))).2.2 hi
  have hmul := mul_le_of_le_one_right hA.le (hδ'.trans (by norm_num))
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [abs_le, Nat.cast_add, Nat.cast_one] at hwin
  have he : (window q m h p T hi k : ℝ) ≤ (m : ℝ) := by
    simp only [window, ite_eq_right h₀]
    linarith [hwin.2]
  exact_mod_cast he

lemma window_mean {q m h k : ℕ} {p T L : ℝ} (hq : 2 ≤ q) (hT : 4 ≤ T)
    (hTC : 2 * (3 * ((q - 1 : ℕ) : ℝ) * 2 ^ (q - 1)) ≤ T)
    (hb : T ^ (4 * (h + 1)) ≤ (m : ℝ) * p ^ (q - 1))
    (hp : 0 < p) (hp' : p ≤ 1) (hk : k < h)
    (hL : p * center q m p h = L) (hL' : L ≤ 2 * T) (hi : Bool) :
    |(m : ℝ) * rowRate q (window q m h p T hi k) p - center q m p (k + 1)| ≤
      center q m p (k + 1) * width h (k + 1) T / 2 := by
  have hT₀ : 0 < T := by linarith
  have hT' : 1 ≤ T := by linarith
  have hδ := width_pos (h := h) (k := k + 1) hT₀
  have hA := center_pos hq hT' hb (show 0 < k + 1 by omega)
  by_cases h₀ : k = 0
  · subst k
    simp only [window, ite_true, rowRate, zero_add, pow_one, sub_sub_cancel, center, stepSum_one,
      sub_self, abs_zero]
    exact div_nonneg (mul_nonneg (by positivity) hδ.le) (by norm_num)
  · have hA₀ := center_pos hq hT' hb (Nat.pos_of_ne_zero h₀)
    have hδ₀ := width_pos (h := h) (k := k) hT₀
    have hδ₀' := width_le_half (by linarith : 2 ≤ T) hk.le
    have hbig : 2 ≤ center q m p k * width h k T := by
      have hc := center_lower hq hT' hb (Nat.pos_of_ne_zero h₀)
        (j := (h + 1 - k) + 1) (by omega)
      unfold width
      rw [mul_one_div]
      apply (le_div_iff₀ (pow_pos hT₀ _)).mpr
      rw [pow_succ] at hc
      calc
        _ ≤ T ^ (h + 1 - k) * T := by
          rw [mul_comm 2]
          exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hT₀.le _)
        _ ≤ _ := hc
    have hwin := (roundWindow_bounds hA₀.le hδ₀.le (hδ₀'.trans (by norm_num))).2.2 hi
    have hn : |((window q m h p T hi k + 1 : ℕ) : ℝ) - center q m p k| ≤
        2 * center q m p k * width h k T := by
      simp only [window, ite_eq_right h₀]
      linarith
    have hnear := rowRate_near (q := q) (m := m) hp hp' hA₀ hδ₀' hn
      (sparse_center hq hT hb hp hk hL hL')
    rw [← center_succ q m k p] at hnear
    apply hnear.trans
    have hw := width_step hT₀ hk
    have hh := mul_le_mul_of_nonneg_right hTC (mul_nonneg hA.le hδ₀.le)
    nlinarith [show center q m p (k + 1) * (width h k T * T) =
      center q m p (k + 1) * width h (k + 1) T by rw [hw]]

lemma window_error_scale {q m h k : ℕ} {p T : ℝ} (hq : 2 ≤ q) (hT : 4 ≤ T)
    (hb : T ^ (4 * (h + 1)) ≤ (m : ℝ) * p ^ (q - 1)) (hk : 0 < k) :
    T ≤ center q m p k * width h k T ^ 2 := by
  have hT' : 1 ≤ T := by linarith
  have hT₀ : 0 < T := by linarith
  let j := h + 1 - k
  have hc := center_lower hq hT' hb hk (j := j + j + 1) (by dsimp [j]; omega)
  rw [pow_add, pow_add, pow_one] at hc
  change T ≤ center q m p k * (1 / T ^ j) ^ 2
  rw [div_pow, one_pow, mul_one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using hc

def windowViolation {q m : ℕ} (h : ℕ) (p T : ℝ) (hi : Bool) (k : ℕ) (j : Fin q)
    (a : Coord q m → Bool) : Prop :=
  if hi then
    window q m h p T true (k + 1) < classCount (streamTest a (fun _ => window q m h p T true k)) j
  else
    classCount (streamTest a (fun _ => window q m h p T false k)) j < window q m h p T false (k + 1)

lemma window_violation_bound {q m h k : ℕ} {p T L : ℝ}
    (hq : 2 ≤ q) (hm : 2 ≤ m) (hT : 4 ≤ T)
    (hTC : 2 * (3 * ((q - 1 : ℕ) : ℝ) * 2 ^ (q - 1)) ≤ T)
    (hb : T ^ (4 * (h + 1)) ≤ (m : ℝ) * p ^ (q - 1))
    (hp : 0 < p) (hp' : p ≤ 1) (hk : k < h)
    (hL : p * center q m p h = L) (hL' : L ≤ 2 * T) (hi : Bool) (j : Fin q) :
    bitProb p (windowViolation h p T hi k j : (Coord q m → Bool) → Prop) ≤ 8 / T := by
  let n := window q m h p T hi k
  let A := center q m p (k + 1)
  let δ := width h (k + 1) T
  let e := A * δ / 2
  let μ := (m : ℝ) * rowRate q n p
  have hA : 0 < A := center_pos hq (by linarith) hb (by omega)
  have hδ : 0 < δ := width_pos (by linarith)
  have hδ' : δ ≤ 1 / 2 := width_le_half (by linarith) (by omega)
  have he : 0 < e := by dsimp [e]; positivity
  have hn : n ≤ m := window_le_m hq hm hT hb hp hp' hk.le hL hL' hi
  have hμ : |μ - A| ≤ e := window_mean hq hT hTC hb hp hp' hk hL hL' hi
  have hwin := roundWindow_bounds hA.le hδ.le (hδ'.trans (by norm_num))
  have hincl : ∀ a : Coord q m → Bool, windowViolation h p T hi k j a →
      e ≤ |(classCount (streamTest a (fun _ => n)) j : ℝ) - μ| := by
    intro a ha
    have hl := (abs_le.mp hμ).1
    have hu := (abs_le.mp hμ).2
    cases hi
    · have hh : (classCount (streamTest a (fun _ => n)) j : ℝ) <
          (roundWindow false A δ : ℝ) := by
        dsimp [n, A, δ]
        apply Nat.cast_lt.mpr
        simpa [windowViolation, window, Nat.succ_ne_zero] using ha
      have hneg := neg_le_abs ((classCount (streamTest a (fun _ => n)) j : ℝ) - μ)
      dsimp [e] at hl ⊢
      linarith [hwin.1]
    · have hh : (roundWindow true A δ : ℝ) <
          (classCount (streamTest a (fun _ => n)) j : ℝ) := by
        dsimp [n, A, δ]
        apply Nat.cast_lt.mpr
        simpa [windowViolation, window, Nat.succ_ne_zero] using ha
      have habs := le_abs_self ((classCount (streamTest a (fun _ => n)) j : ℝ) - μ)
      dsimp [e] at hu ⊢
      linarith [hwin.2.1]
  have hθ := rowRate_nonneg_le_one (q := q) (n := n) hp.le hp'
  have hμ' : μ ≤ 2 * A := by
    have hh := (abs_le.mp hμ).2
    dsimp [e] at hh
    nlinarith [mul_le_mul_of_nonneg_left hδ' hA.le]
  have hv : (m : ℝ) * (rowRate q n p * (1 - rowRate q n p)) ≤ 2 * A := by
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hθ.1)
      (sub_le_self _ hθ.1)).trans hμ'
  have hs : T ≤ A * δ ^ 2 := window_error_scale hq hT hb (by omega)
  calc
    _ ≤ bitProb p (fun a : Coord q m → Bool =>
      e ≤ |(classCount (streamTest a (fun _ => n)) j : ℝ) - μ|) :=
        bitProb_mono hp.le hp' hincl
    _ ≤ (m : ℝ) * (rowRate q n p * (1 - rowRate q n p)) / e ^ 2 :=
      classCount_tail hn hp.le hp' j he
    _ ≤ (2 * A) / e ^ 2 := div_le_div_of_nonneg_right hv (sq_nonneg _)
    _ = 8 / (A * δ ^ 2) := by
      dsimp only [e]
      field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by linarith) hs

lemma bracket_bad_bound {q m h : ℕ} {p T L : ℝ}
    (hq : 2 ≤ q) (hm : 2 ≤ m) (hT : 4 ≤ T)
    (hTC : 2 * (3 * ((q - 1 : ℕ) : ℝ) * 2 ^ (q - 1)) ≤ T)
    (hb : T ^ (4 * (h + 1)) ≤ (m : ℝ) * p ^ (q - 1))
    (hp : 0 < p) (hp' : p ≤ 1)
    (hL : p * center q m p h = L) (hL' : L ≤ 2 * T) :
    bitProb (I := Coord q m) p
      (bracketBad h (window q m h p T false) (window q m h p T true)) ≤
      (h : ℝ) * q * 2 * (8 / T) := by
  let J := Fin h × Fin q × Bool
  let bad : J → (Coord q m → Bool) → Prop := fun i => windowViolation h p T i.2.2 i.1.val i.2.1
  have hsub : ∀ a : Coord q m → Bool,
      bracketBad h (window q m h p T false) (window q m h p T true) a →
      ∃ i, bad i a := by
    intro a ha
    by_contra hn
    apply ha
    intro k hk j
    have hl := fun hh : bad (⟨k, hk⟩, j, false) a => hn ⟨_, hh⟩
    have hu := fun hh : bad (⟨k, hk⟩, j, true) a => hn ⟨_, hh⟩
    exact ⟨Nat.le_of_not_gt hl, Nat.le_of_not_gt hu⟩
  calc
    _ ≤ bitProb p (fun a => ∃ i, bad i a) := bitProb_mono hp.le hp' hsub
    _ ≤ ∑ i, bitProb p (bad i) := bitProb_union hp.le hp' bad
    _ ≤ ∑ _i : J, 8 / T := Finset.sum_le_sum fun i _ =>
      window_violation_bound hq hm hT hTC hb hp hp' i.1.isLt hL hL' _ _
    _ = _ := by simp [J, Nat.cast_mul, mul_assoc, div_eq_mul_inv]

lemma center_critical (q m h : ℕ) (p : ℝ) :
    p * center q m p h =
      (m : ℝ) ^ stepSum (q - 1) h * p ^ stepSum (q - 1) (h + 1) := by
  rw [center, stepSum_succ, mul_pow, ← pow_mul, pow_add, pow_one]
  ring

lemma base_critical (q m h : ℕ) (p : ℝ) :
    ((m : ℝ) * p ^ (q - 1)) ^ ((q - 1) * stepSum (q - 1) h + 1) =
      (m : ℝ) * (p * center q m p h) ^ (q - 1) := by
  rw [center, mul_pow p, ← pow_mul, pow_succ, Nat.mul_comm (q - 1) (stepSum (q - 1) h)]
  ring

lemma root_scale {K : ℕ} (hK : 0 < K) (m : ℕ) :
    ((m : ℝ) ^ (1 / (K : ℝ))) ^ K = (m : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m),
    div_mul_cancel₀ 1 (Nat.cast_ne_zero.mpr hK.ne'), Real.rpow_one]

lemma small_probability {q m h : ℕ} {p T L : ℝ} (hq : 2 ≤ q) (hh : 1 ≤ h)
    (hT : 4 ≤ T) (hb : T ^ (4 * (h + 1)) ≤ (m : ℝ) * p ^ (q - 1))
    (hp : 0 < p) (hL : p * center q m p h = L) (hL' : L ≤ 2 * T) :
    p * T ≤ 1 / T := by
  have hs := sparse_center hq hT hb hp (show 0 < h by omega) hL hL'
  simp only [center, stepSum, Finset.range_zero, Finset.sum_empty, pow_zero, mul_one,
    width, Nat.sub_zero] at hs
  have hu : T ^ 2 ≤ T ^ (h + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hT₀ : 0 < T := by linarith
  have hs' : p ≤ 1 / T ^ 2 := by
    apply hs.trans
    calc
      _ ≤ 1 / T ^ (h + 1) := by
        apply div_le_self (by positivity)
        norm_num
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) hu
  calc
    _ ≤ (1 / T ^ 2) * T := mul_le_mul_of_nonneg_right hs' hT₀.le
    _ = _ := by field_simp

lemma last_window_error {q m h : ℕ} {p T L : ℝ} (hq : 2 ≤ q) (hh : 1 ≤ h)
    (hT : 4 ≤ T) (hb : T ^ (4 * (h + 1)) ≤ (m : ℝ) * p ^ (q - 1))
    (hp : 0 < p) (hL : p * center q m p h = L) (hi : Bool) :
    |((window q m h p T hi h + 1 : ℕ) : ℝ) * p - L| ≤ L / T + 2 * p := by
  have hA := center_pos hq (by linarith) hb hh
  have hδ := width_pos (h := h) (k := h) (by linarith : 0 < T)
  have hδ' := width_le_half (h := h) (k := h) (by linarith : 2 ≤ T) le_rfl
  have hwin := (roundWindow_bounds hA.le hδ.le (hδ'.trans (by norm_num))).2.2 hi
  rw [show ((window q m h p T hi h + 1 : ℕ) : ℝ) * p - L =
      p * (((roundWindow hi (center q m p h) (width h h T) + 1 : ℕ) : ℝ) -
        center q m p h) by simp [window, show h ≠ 0 by omega, ← hL]; ring,
    abs_mul, abs_of_pos hp]
  calc
    _ ≤ p * (center q m p h * width h h T + 2) := mul_le_mul_of_nonneg_left hwin hp.le
    _ = L / T + 2 * p := by
      rw [width, show h + 1 - h = 1 by omega, pow_one, ← hL]
      ring

lemma stream_limit (q h : ℕ) (hq : 2 ≤ q) (hh : 1 ≤ h) (p : ℕ → ℝ)
    (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1) (c z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hcrit : Tendsto (fun m : ℕ => p m * center q m (p m) h - Real.log (m : ℝ))
      atTop (𝓝 c)) :
    Tendsto (fun m : ℕ => bitExpect (p m) (fun a : Coord q m → Bool =>
      z ^ inactive (timeOf (streamEligible a) (h + 1)))) atTop
      (𝓝 (Real.exp ((q : ℝ) * ((q - 1 : ℕ) : ℝ) * Real.exp (-c) * (z - 1)))) := by
  let D := (q - 1) * stepSum (q - 1) h + 1
  let K := 4 * (h + 1) * D
  let γ : ℝ := 1 / (K : ℝ)
  let T : ℕ → ℝ := fun m => (m : ℝ) ^ γ
  let L : ℕ → ℝ := fun m => p m * center q m (p m) h
  let n : Bool → ℕ → ℕ → ℕ := fun hi m => window q m h (p m) (T m) hi
  let G : ℝ := Real.exp ((q : ℝ) * ((q - 1 : ℕ) : ℝ) * Real.exp (-c) * (z - 1))
  have hD : 0 < D := by dsimp [D]; omega
  have hK : 0 < K := by dsimp [K]; positivity
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hm : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT : Tendsto T atTop atTop := (tendsto_rpow_atTop hγ).comp hm
  have hlog := Real.tendsto_log_atTop.comp hm
  have hlogdiv : Tendsto (fun m : ℕ => Real.log (m : ℝ) / T m) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero).comp hm
  have hLdiv : Tendsto (fun m => L m / T m) atTop (𝓝 0) := by
    have h := (hcrit.div_atTop hT).add hlogdiv
    simp only [zero_add] at h
    apply h.congr'
    filter_upwards [] with m
    change (L m - Real.log (m : ℝ)) / T m + Real.log (m : ℝ) / T m = L m / T m
    rw [sub_div]
    ring
  have hTinv : Tendsto (fun m => 1 / T m) atTop (𝓝 0) := hT.const_div_atTop 1
  have hbig : ∀ᶠ m : ℕ in atTop,
      2 ≤ m ∧ 4 ≤ T m ∧ 2 * (3 * ((q - 1 : ℕ) : ℝ) * 2 ^ (q - 1)) ≤ T m ∧
      1 ≤ L m ∧ L m ≤ 2 * T m ∧ 0 < p m ∧
      T m ^ (4 * (h + 1)) ≤ (m : ℝ) * p m ^ (q - 1) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hT.eventually_ge_atTop 4,
      hT.eventually_ge_atTop (2 * (3 * ((q - 1 : ℕ) : ℝ) * 2 ^ (q - 1))),
      hlog.eventually_ge_atTop (2 - c),
      hcrit.eventually_const_lt (show c - 1 < c by linarith),
      hLdiv.eventually_lt_const (show (0 : ℝ) < 2 by norm_num)]
      with m hm hT₁ hTC hlog hclose hdiv
    have hL₁ : 1 ≤ L m := by
      change c - 1 < L m - Real.log (m : ℝ) at hclose
      change 2 - c ≤ Real.log (m : ℝ) at hlog
      linarith
    have hL₂ : L m ≤ 2 * T m := (div_le_iff₀ (by linarith)).mp hdiv.le
    have hp' : 0 < p m := by
      by_contra! h
      have hzero := le_antisymm h (hp m).1
      simp [L, hzero] at hL₁
      norm_num at hL₁
    have hb₀ : 0 ≤ (m : ℝ) * p m ^ (q - 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp'.le _)
    have hbp : (T m ^ (4 * (h + 1))) ^ D ≤ ((m : ℝ) * p m ^ (q - 1)) ^ D := by
      rw [← pow_mul, show 4 * (h + 1) * D = K from rfl, root_scale hK, base_critical]
      have hpow : 1 ≤ (p m * center q m (p m) h) ^ (q - 1) := one_le_pow₀ hL₁
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hpow
    have hb : T m ^ (4 * (h + 1)) ≤ (m : ℝ) * p m ^ (q - 1) := by
      by_contra! hn
      exact (not_lt_of_ge hbp) (pow_lt_pow_left₀ hn hb₀ hD.ne')
    exact ⟨hm, hT₁, hTC, hL₁, hL₂, hp', hb⟩
  have hpT : ∀ᶠ m in atTop, p m * T m ≤ 1 / T m := hbig.mono fun m hm =>
    small_probability hq hh hm.2.1 hm.2.2.2.2.2.2 hm.2.2.2.2.2.1 rfl hm.2.2.2.2.1
  have hpzero : Tendsto p atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTinv
      (Eventually.of_forall fun m => (hp m).1) (by
        filter_upwards [hbig, hpT] with m hm hs
        exact (le_mul_of_one_le_right (hp m).1 (by linarith [hm.2.1])).trans hs)
  have hpL : Tendsto (fun m => p m * L m) atTop (𝓝 0) := by
    have hu : Tendsto (fun m => 2 * (1 / T m)) atTop (𝓝 0) := by
      simpa using hTinv.const_mul 2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact hbig.mono fun m hm => mul_nonneg (hp m).1 (by linarith [hm.2.2.2.1])
    · filter_upwards [hbig, hpT] with m hm hs
      have hb := mul_le_mul_of_nonneg_left hm.2.2.2.2.1 (hp m).1
      nlinarith [mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 2 by norm_num)]
  have hErr (hi : Bool) :
      Tendsto (fun m => ((n hi m h + 1 : ℕ) : ℝ) * p m - L m) atTop (𝓝 0) := by
    have hu : Tendsto (fun m => L m / T m + 2 * p m) atTop (𝓝 0) := by
      simpa using hLdiv.add (hpzero.const_mul 2)
    have hl : Tendsto (fun m => -(L m / T m + 2 * p m)) atTop (𝓝 0) := by simpa using hu.neg
    have he := hbig.mono fun m hm => last_window_error hq hh hm.2.1 hm.2.2.2.2.2.2
      hm.2.2.2.2.2.1 (L := L m) rfl hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
      (he.mono fun _ ht => (abs_le.mp ht).1) (he.mono fun _ ht => (abs_le.mp ht).2)
  have hf (hi : Bool) : Tendsto (fun m : ℕ => bitExpect (p m) (fun a : Coord q m → Bool =>
      z ^ outsideCount (streamTest a (fun _ => n hi m h)))) atTop (𝓝 G) := by
    have hcen : Tendsto (fun m : ℕ =>
        ((n hi m h + 1 : ℕ) : ℝ) * p m - Real.log (m : ℝ)) atTop (𝓝 c) := by
      have ht := (hErr hi).add hcrit
      simp only [zero_add] at ht
      apply ht.congr'
      filter_upwards [] with m
      change (((n hi m h + 1 : ℕ) : ℝ) * p m - L m) + (L m - Real.log (m : ℝ)) = _
      ring
    have hsq : Tendsto (fun m => ((n hi m h + 1 : ℕ) : ℝ) * |p m| ^ 2) atTop (𝓝 0) := by
      have ht := ((hErr hi).mul hpzero).add hpL
      simp only [mul_zero, zero_add] at ht
      apply ht.congr'
      filter_upwards [] with m
      rw [abs_of_nonneg (hp m).1]
      ring
    apply (tendsto_test_pgf (q := q) (z := z) hpzero hsq hcen).congr'
    filter_upwards [hbig] with m hm
    exact (stream_test_pgf (q := q) (window_le_m hq hm.1 hm.2.1 hm.2.2.2.2.2.2
      hm.2.2.2.2.2.1 (hp m).2 le_rfl (L := L m) rfl hm.2.2.2.2.1 hi) (p m) z).symm
  let bad : ℕ → ℝ := fun m => bitProb (I := Coord q m) (p m) (bracketBad h (n false m) (n true m))
  have hbad : Tendsto bad atTop (𝓝 0) := by
    have ht : Tendsto (fun m => (h : ℝ) * q * 2 * (8 / T m)) atTop (𝓝 0) := by
      simpa using (hT.const_div_atTop 8).const_mul ((h : ℝ) * q * 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun m => bitProb_nonneg (hp m).1 (hp m).2 _)
      (hbig.mono fun m hm => bracket_bad_bound hq hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.2.2.2
        hm.2.2.2.2.2.1 (hp m).2 (L := L m) rfl hm.2.2.2.2.1)
  have hl := (hf false).sub hbad
  have hu := (hf true).add hbad
  simp only [sub_zero, add_zero] at hl hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (Eventually.of_forall fun m => (stream_pgf_bracket (q := q) (m := m)
      (hp m).1 (hp m).2 hz hz' (n false m) (n true m) (by simp [n, window])).1)
    (Eventually.of_forall fun m => (stream_pgf_bracket (q := q) (m := m)
      (hp m).1 (hp m).2 hz hz' (n false m) (n true m) (by simp [n, window])).2)

end PEqualNP.Outside.L_lib_3264

theorem PEqualNP.Outside.L_lib_3264 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q d : Nat, 2 ≤ q → 2 ≤ d → ∀ p : Nat → ℝ, (∀ m, 0 ≤ p m ∧ p m ≤ 1) →
  let S := fun (k : Nat) => (Finset.range k).sum (fun j => (q-1)^j)
  let gen := fun (m : Nat) (z : ℝ) =>
    let V := Fin q × Fin m
    let U := (Finset.univ : Finset V)
    let Q := (Finset.univ : Finset (Fin q))
    let col : V → Fin q := Prod.fst
    let R := (U ×ˢ Q).filter (fun e => col e.1 ≠ e.2)
    let E := (U ×ˢ U).filter (fun e => col e.1 < col e.2)
    let step := fun (a : Finset (V × Fin q)) (h : Finset (V × V)) (T : Finset V) =>
      T ∪ U.filter (fun x => ∀ j : Fin q, col x ≠ j →
        (x,j) ∈ a ∨ ∃ y ∈ T, col y = j ∧ ((x,y) ∈ h ∨ (y,x) ∈ h))
    let active := fun (a : Finset (V × Fin q)) (h : Finset (V × V)) (k : Nat) =>
      Nat.rec (motive := fun _ => Finset V) (∅ : Finset V) (fun _ T => step a h T) k
    let wt := fun (prob : ℝ) (M k : Nat) => prob ^ k * (1-prob) ^ (M-k)
    R.powerset.sum (fun a => wt (p m) R.card a.card *
      E.powerset.sum (fun h => wt (p m) E.card h.card * z ^ (U \ active a h d).card))
  ∀ c : ℝ, Filter.Tendsto (fun m : Nat =>
    (m : ℝ)^(S (d-1)) * (p m)^(S d) - Real.log (m : ℝ)) Filter.atTop (nhds c) →
    ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      Filter.Tendsto (fun m : Nat => gen m z) Filter.atTop
        (nhds (Real.exp ((q : ℝ) * ((q : ℝ)-1) * Real.exp (-c) * (z-1)))) := by
  intro q d hq hd p hp
  dsimp only
  intro c hc z hz hz1
  have hd1 : d - 1 + 1 = d := by omega
  have hc1 : Filter.Tendsto (fun m : Nat => p m * PEqualNP.Outside.L_lib_3264.center q m (p m) (d - 1) - Real.log (m : Real))
      Filter.atTop (nhds c) := by
    simpa only [PEqualNP.Outside.L_lib_3264.center_critical, hd1, PEqualNP.Outside.L_lib_3264.stepSum] using hc
  have ht := PEqualNP.Outside.L_lib_3264.stream_limit q (d - 1) hq (by omega) p hp c z hz hz1 hc1
  rw [hd1, Nat.cast_sub (by omega : 1 <= q), Nat.cast_one] at ht
  apply ht.congr'
  filter_upwards [] with m
  exact (PEqualNP.Outside.L_lib_3264.graph_gen_identity q m d (p m) z).symm
