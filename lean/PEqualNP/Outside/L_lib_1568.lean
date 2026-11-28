import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1568

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

section Combinatorics

private def flip {n : Nat} (i : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ A then A.erase i else insert i A

private lemma flip_invol {n : Nat} (i : Fin n) (A : Finset (Fin n)) :
    flip i (flip i A) = A := by
  unfold flip
  by_cases h : i ∈ A
  · simp [h, insert_erase]
  · simp [h, erase_insert]

private lemma mem_flip {n : Nat} (i j : Fin n) (A : Finset (Fin n)) :
    j ∈ flip i A ↔ (j = i ∧ i ∉ A) ∨ (j ≠ i ∧ j ∈ A) := by
  unfold flip
  by_cases h : i ∈ A
  · simp only [h, ↓reduceIte, mem_erase, not_true_eq_false, and_false, false_or]
  · simp only [h, ↓reduceIte, mem_insert, not_false_eq_true, and_true]
    by_cases hji : j = i
    · subst hji; simp [h]
    · simp [hji]

private def mult {n m : Nat} (row : Fin m → Finset (Fin n)) (A : Finset (Fin n)) : Nat :=
  (Finset.univ.filter (fun k : Fin m => row k = A)).card

private lemma sum_mult {n m : Nat} (row : Fin m → Finset (Fin n)) :
    ∑ A : Finset (Fin n), mult row A = m := by
  have h := Finset.card_eq_sum_card_fiberwise (f := row) (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Finset (Fin n)))) (fun _ _ => mem_univ _)
  simpa [mult] using h.symm

private def ovC {n : Nat} (c : Finset (Fin n) → Nat) (i : Fin n) : Nat :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A), min (c A) (c (insert i A))

private lemma sum_split_axis {n : Nat} (i : Fin n) (f : Finset (Fin n) → Nat) :
    ∑ A : Finset (Fin n), f A =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A), (f A + f (insert i A)) := by
  let S0 := Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A)
  let S1 := Finset.univ.filter (fun A : Finset (Fin n) => i ∈ A)
  have hdisj : Disjoint S0 S1 := by
    rw [disjoint_left]
    intro A h0 h1
    exact (mem_filter.mp h0).2 (mem_filter.mp h1).2
  have hunion : (Finset.univ : Finset (Finset (Fin n))) = S0 ∪ S1 := by
    ext A
    simp only [S0, S1, mem_univ, mem_union, mem_filter, true_and, true_iff]
    exact em' (i ∈ A)
  have hS1 : S1 = S0.image (insert i) := by
    ext B
    simp only [S0, S1, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hB
      exact ⟨B.erase i, notMem_erase i B, insert_erase hB⟩
    · rintro ⟨A, _, rfl⟩
      exact mem_insert_self i A
  have hinj : Set.InjOn (insert i) (S0 : Set (Finset (Fin n))) := by
    intro A1 hA1 A2 hA2 heq
    have h1 : i ∉ A1 := (mem_filter.mp hA1).2
    have h2 : i ∉ A2 := (mem_filter.mp hA2).2
    have := congrArg (fun X => X.erase i) heq
    simpa [erase_insert h1, erase_insert h2] using this
  conv_lhs => rw [hunion]
  rw [sum_union hdisj, hS1, sum_image hinj, ← sum_add_distrib]

private lemma sum_split_two_axes {n : Nat} (i r : Fin n) (hne : i ≠ r) (f : Finset (Fin n) → Nat) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A), f A =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A ∧ r ∉ A),
        (f A + f (insert r A)) := by
  let S := Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A)
  let S0 := Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A ∧ r ∉ A)
  let S1 := Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A ∧ r ∈ A)
  have hdisj : Disjoint S0 S1 := by
    rw [disjoint_left]
    intro A h0 h1
    exact (mem_filter.mp h0).2.2 (mem_filter.mp h1).2.2
  have hunion : S = S0 ∪ S1 := by
    ext A
    simp only [S, S0, S1, mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hS1 : S1 = S0.image (insert r) := by
    ext B
    simp only [S0, S1, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hiB, hrB⟩
      refine ⟨B.erase r, ⟨fun h => hiB (mem_of_mem_erase h), notMem_erase r B⟩, insert_erase hrB⟩
    · rintro ⟨A, ⟨hiA, _⟩, rfl⟩
      exact ⟨by simp [hne, hiA], mem_insert_self r A⟩
  have hinj : Set.InjOn (insert r) (S0 : Set (Finset (Fin n))) := by
    intro A1 hA1 A2 hA2 heq
    have h1 : r ∉ A1 := (mem_filter.mp hA1).2.2
    have h2 : r ∉ A2 := (mem_filter.mp hA2).2.2
    have := congrArg (fun X => X.erase r) heq
    simpa [erase_insert h1, erase_insert h2] using this
  change ∑ A ∈ S, f A = _
  conv_lhs => rw [hunion]
  rw [sum_union hdisj, hS1, sum_image hinj, ← sum_add_distrib]

private def comp {n : Nat} (r : Fin n) (c : Finset (Fin n) → Nat) (A : Finset (Fin n)) : Nat :=
  if r ∈ A then min (c (A.erase r)) (c A) else max (c A) (c (insert r A))

private lemma sum_comp {n : Nat} (r : Fin n) (c : Finset (Fin n) → Nat) :
    ∑ A : Finset (Fin n), comp r c A = ∑ A : Finset (Fin n), c A := by
  rw [sum_split_axis r (comp r c), sum_split_axis r c]
  apply sum_congr rfl
  intro A hA
  have hr : r ∉ A := (mem_filter.mp hA).2
  simp only [comp, hr, ↓reduceIte, mem_insert_self, erase_insert hr]
  omega

private lemma ovC_comp_ge {n : Nat} (r i : Fin n) (c : Finset (Fin n) → Nat) :
    ovC c i ≤ ovC (comp r c) i := by
  by_cases hri : i = r
  · subst hri
    unfold ovC
    apply le_of_eq
    apply sum_congr rfl
    intro A hA
    have hi : i ∉ A := (mem_filter.mp hA).2
    simp only [comp, hi, ↓reduceIte, mem_insert_self, erase_insert hi]
    omega
  · unfold ovC
    rw [sum_split_two_axes i r hri, sum_split_two_axes i r hri]
    apply sum_le_sum
    intro A hA
    have ⟨hiA, hrA⟩ := (mem_filter.mp hA).2
    have hr_iA : r ∉ insert i A := by simp [Ne.symm hri, hrA]
    have hcomm : insert i (insert r A) = insert r (insert i A) := insert_comm i r A
    simp only [comp, hrA, hr_iA, ↓reduceIte, mem_insert_self, erase_insert hrA, hcomm,
      erase_insert hr_iA]
    omega

private lemma comp_le_one_imp {n : Nat} (r : Fin n) (c : Finset (Fin n) → Nat)
    (h : ∀ A, comp r c A ≤ 1) : ∀ A, c A ≤ 1 := by
  intro A
  by_cases hr : r ∈ A
  · have h0 := h (A.erase r)
    have hnot : r ∉ A.erase r := notMem_erase r A
    simp only [comp, hnot, ↓reduceIte, insert_erase hr] at h0
    omega
  · have h0 := h A
    simp only [comp, hr, ↓reduceIte] at h0
    omega

private lemma comp_preserves_mono {n : Nat} (r j : Fin n) (c : Finset (Fin n) → Nat)
    (hj : ∀ A, j ∉ A → c (insert j A) ≤ c A) :
    ∀ A, j ∉ A → comp r c (insert j A) ≤ comp r c A := by
  intro A hjA
  by_cases hjr : j = r
  · subst hjr
    simp only [comp, hjA, ↓reduceIte, mem_insert_self, erase_insert hjA]
    omega
  · by_cases hrA : r ∈ A
    · have hrj : r ∈ insert j A := mem_insert_of_mem hrA
      have hjEr : j ∉ A.erase r := fun h => hjA (mem_of_mem_erase h)
      have hcomm : (insert j A).erase r = insert j (A.erase r) := by
        ext x
        simp only [mem_erase, mem_insert]
        constructor
        · rintro ⟨hxr, rfl | hxA⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxr, hxA⟩
        · rintro (rfl | ⟨hxr, hxA⟩)
          · exact ⟨hjr, Or.inl rfl⟩
          · exact ⟨hxr, Or.inr hxA⟩
      simp only [comp, hrA, hrj, ↓reduceIte, hcomm]
      have h1 := hj (A.erase r) hjEr
      have h2 := hj A hjA
      omega
    · have hrj : r ∉ insert j A := by simp [Ne.symm hjr, hrA]
      have hcomm : insert r (insert j A) = insert j (insert r A) := insert_comm r j A
      have hjrA : j ∉ insert r A := by simp [hjr, hjA]
      simp only [comp, hrA, hrj, ↓reduceIte, hcomm]
      have h1 := hj A hjA
      have h2 := hj (insert r A) hjrA
      omega

private lemma comp_mono_self {n : Nat} (r : Fin n) (c : Finset (Fin n) → Nat) :
    ∀ A, r ∉ A → comp r c (insert r A) ≤ comp r c A := by
  intro A hrA
  simp only [comp, hrA, ↓reduceIte, mem_insert_self, erase_insert hrA]
  omega

private def sortUpTo {n : Nat} : (k : Nat) → k ≤ n → (Finset (Fin n) → Nat) → (Finset (Fin n) → Nat)
  | 0, _, c => c
  | k + 1, hk, c => comp ⟨k, hk⟩ (sortUpTo k (Nat.le_of_succ_le hk) c)

private lemma sortUpTo_props {n : Nat} (k : Nat) (hk : k ≤ n) (c : Finset (Fin n) → Nat) :
    (∑ A : Finset (Fin n), sortUpTo k hk c A = ∑ A : Finset (Fin n), c A) ∧
    (∀ i : Fin n, ovC c i ≤ ovC (sortUpTo k hk c) i) ∧
    ((∀ A, sortUpTo k hk c A ≤ 1) → ∀ A, c A ≤ 1) ∧
    (∀ j : Fin n, j.val < k → ∀ A, j ∉ A → sortUpTo k hk c (insert j A) ≤ sortUpTo k hk c A) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun _ => le_rfl, id, fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨hsum, hov, hle1, hmono⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [sortUpTo, sum_comp, hsum]
    · intro i
      exact le_trans (hov i) (ovC_comp_ge ⟨k, hk⟩ i _)
    · intro h
      exact hle1 (comp_le_one_imp ⟨k, hk⟩ _ h)
    · intro j hj A hjA
      simp only [sortUpTo]
      by_cases hjk : j.val < k
      · exact comp_preserves_mono ⟨k, hk⟩ j _ (hmono j hjk) A hjA
      · have heq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst heq
        exact comp_mono_self ⟨k, hk⟩ _ A hjA

private lemma down_mono_subset {n : Nat} {c : Finset (Fin n) → Nat}
    (hmono : ∀ i : Fin n, ∀ A, i ∉ A → c (insert i A) ≤ c A) :
    ∀ A B : Finset (Fin n), A ⊆ B → c B ≤ c A := by
  intro A B hAB
  have hdiff : B = A ∪ (B \ A) := (union_sdiff_of_subset hAB).symm
  rw [hdiff]
  generalize B \ A = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    by_cases hxA : x ∈ A
    · have : A ∪ insert x s = A ∪ s := by
        ext y
        simp only [mem_union, mem_insert]
        constructor
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hxA
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      rw [this]; exact ih
    · have : A ∪ insert x s = insert x (A ∪ s) := by
        ext y; simp only [mem_union, mem_insert]; tauto
      rw [this]
      exact le_trans (hmono x (A ∪ s) (by simp [hxA, hxs])) ih

private lemma ovC_of_down_mono {n : Nat} {c : Finset (Fin n) → Nat}
    (hmono : ∀ i : Fin n, ∀ A, i ∉ A → c (insert i A) ≤ c A) (i : Fin n) :
    ovC c i = ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => i ∈ B), c B := by
  unfold ovC
  have h1 : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A), min (c A) (c (insert i A)) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A), c (insert i A) := by
    apply sum_congr rfl
    intro A hA
    exact min_eq_right (hmono i A (mem_filter.mp hA).2)
  rw [h1]
  have hS1 : Finset.univ.filter (fun B : Finset (Fin n) => i ∈ B) =
      (Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A)).image (insert i) := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hB; exact ⟨B.erase i, notMem_erase i B, insert_erase hB⟩
    · rintro ⟨A, _, rfl⟩; exact mem_insert_self i A
  have hinj : Set.InjOn (insert i)
      ((Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    intro A1 hA1 A2 hA2 heq
    have h1' : i ∉ A1 := (mem_filter.mp hA1).2
    have h2' : i ∉ A2 := (mem_filter.mp hA2).2
    have := congrArg (fun X => X.erase i) heq
    simpa [erase_insert h1', erase_insert h2'] using this
  rw [hS1, sum_image hinj]

private def bdryDir {n : Nat} (U : Finset (Finset (Fin n))) (i : Fin n) : Nat :=
  (Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A ∧ A ∈ U ∧ insert i A ∉ U)).card

private def ovSet {n : Nat} (U : Finset (Finset (Fin n))) (i : Fin n) : Nat :=
  (U.filter (fun B => i ∈ B)).card

private lemma bdryDir_add_two_ovSet {n : Nat} (U : Finset (Finset (Fin n)))
    (hdown : ∀ A B, A ⊆ B → B ∈ U → A ∈ U) (i : Fin n) :
    bdryDir U i + 2 * ovSet U i = U.card := by
  have hcard : U.card = ∑ A : Finset (Fin n), if A ∈ U then 1 else 0 := by simp
  have hbdry : bdryDir U i =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A),
        if A ∈ U ∧ insert i A ∉ U then 1 else 0 := by
    unfold bdryDir
    rw [card_filter, sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : i ∉ A <;> simp [h]
  have hov : ovSet U i =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A),
        if insert i A ∈ U then 1 else 0 := by
    unfold ovSet
    have hfilt : U.filter (fun B => i ∈ B) =
        (Finset.univ.filter (fun B : Finset (Fin n) => i ∈ B)).filter (fun B => B ∈ U) := by
      ext B; simp only [mem_filter, mem_univ, true_and]; tauto
    rw [hfilt, card_filter]
    have hS1 : Finset.univ.filter (fun B : Finset (Fin n) => i ∈ B) =
        (Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A)).image (insert i) := by
      ext B
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hB; exact ⟨B.erase i, notMem_erase i B, insert_erase hB⟩
      · rintro ⟨A, _, rfl⟩; exact mem_insert_self i A
    have hinj : Set.InjOn (insert i)
        ((Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
      intro A1 hA1 A2 hA2 heq
      have h1' : i ∉ A1 := (mem_filter.mp hA1).2
      have h2' : i ∉ A2 := (mem_filter.mp hA2).2
      have := congrArg (fun X => X.erase i) heq
      simpa [erase_insert h1', erase_insert h2'] using this
    rw [hS1, sum_image hinj]
  rw [hcard, sum_split_axis i (fun A => if A ∈ U then 1 else 0), hbdry, hov, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  by_cases h1 : insert i A ∈ U
  · have h0 : A ∈ U := hdown A (insert i A) (subset_insert i A) h1
    simp [h0, h1]
  · by_cases h0 : A ∈ U <;> simp [h0, h1]

private lemma choose_ge_self_of_pos {m k : Nat} (hk1 : 1 ≤ k) (hkm : k + 1 ≤ m) :
    m ≤ m.choose k := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [Nat.choose_succ_succ]
      by_cases hk0 : k' = 0
      · subst hk0
        simp [Nat.choose_one_right]
      · by_cases hkm' : k' + 1 = m
        · have hkm'' : k'.succ = m := hkm'
          rw [hkm'', Nat.choose_self]
          have : m ≤ m.choose k' := by
            have hk'' : k' = m - 1 := by omega
            have : m.choose (m - 1) = m := by
              rw [← Nat.choose_symm (by omega), show m - (m - 1) = 1 by omega, Nat.choose_one_right]
            rw [hk'', this]
          omega
        · have h1 : m ≤ m.choose k' := ih (by omega) (by omega)
          have h2 : 1 ≤ m.choose k'.succ := Nat.choose_pos (by omega)
          omega

private lemma flow_cancel_nat {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) :
    (n - k) * (n - 1).choose (k - 1) = k * (n - 1).choose k := by
  have h := Nat.choose_succ_right_eq (n - 1) (k - 1)
  have h1 : k - 1 + 1 = k := by omega
  have h2 : n - 1 - (k - 1) = n - k := by omega
  rw [h1, h2] at h
  linarith

private lemma boundary_ge_n_mul_pred {n : Nat} (hn : 3 ≤ n) (U : Finset (Finset (Fin n)))
    (h1 : ∀ i : Fin n, ({i} : Finset (Fin n)) ∈ U)
    (h2 : ∀ i : Fin n, (Finset.univ.erase i : Finset (Fin n)) ∉ U) :
    n * (n - 1) ≤ ∑ i : Fin n, bdryDir U i := by
  let ind : Finset (Fin n) → ℚ := fun A => if A ∈ U then 1 else 0
  let fl : Nat → ℚ := fun k => ((n - 1 : Nat) : ℚ) / (((n - 1).choose k : Nat) : ℚ)
  have hfl_bounds : ∀ k, 1 ≤ k → k ≤ n - 2 → (0 : ℚ) ≤ fl k ∧ fl k ≤ 1 := by
    intro k hk1 hk2
    have hch : n - 1 ≤ (n - 1).choose k := choose_ge_self_of_pos hk1 (by omega)
    have hpos : (0 : ℚ) < (((n - 1).choose k : Nat) : ℚ) := by
      exact_mod_cast (show 0 < (n - 1).choose k by omega)
    have hle : ((n - 1 : Nat) : ℚ) ≤ (((n - 1).choose k : Nat) : ℚ) := by exact_mod_cast hch
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos), (div_le_one hpos).mpr hle⟩
  have hfl_cancel : ∀ k, 2 ≤ k → k ≤ n - 2 →
      ((n - k : Nat) : ℚ) * fl k = (k : ℚ) * fl (k - 1) := by
    intro k hk1 hk2
    have hch1 : 0 < (n - 1).choose k := Nat.choose_pos (by omega)
    have hch2 : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
    have hq1 : (((n - 1).choose k : Nat) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hch1
    have hq2 : (((n - 1).choose (k - 1) : Nat) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hch2
    have hnat : ((n - k : Nat) : ℚ) * (((n - 1).choose (k - 1) : Nat) : ℚ) =
        (k : ℚ) * (((n - 1).choose k : Nat) : ℚ) := by
      exact_mod_cast flow_cancel_nat hk1 (by omega)
    unfold fl
    rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hq1 hq2]
    calc ((n - k : Nat) : ℚ) * ((n - 1 : Nat) : ℚ) * (((n - 1).choose (k - 1) : Nat) : ℚ)
        = ((n - k : Nat) : ℚ) * (((n - 1).choose (k - 1) : Nat) : ℚ) * ((n - 1 : Nat) : ℚ) := by ring
      _ = (k : ℚ) * (((n - 1).choose k : Nat) : ℚ) * ((n - 1 : Nat) : ℚ) := by rw [hnat]
      _ = (k : ℚ) * ((n - 1 : Nat) : ℚ) * (((n - 1).choose k : Nat) : ℚ) := by ring
  let mid := Finset.univ.filter (fun A : Finset (Fin n) => 1 ≤ A.card ∧ A.card ≤ n - 2)
  let S : ℚ := ∑ A ∈ mid, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ A),
    fl A.card * (ind A - ind (insert i A))
  have hS_le : S ≤ ((∑ i : Fin n, bdryDir U i : Nat) : ℚ) := by
    have hstep1 : S ≤ ∑ A ∈ mid, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ A),
        (if A ∈ U ∧ insert i A ∉ U then (1 : ℚ) else 0) := by
      apply sum_le_sum
      intro A hA
      have ⟨hc1, hc2⟩ := (mem_filter.mp hA).2
      have ⟨hfl0, hfl1⟩ := hfl_bounds A.card hc1 hc2
      apply sum_le_sum
      intro i _
      by_cases hAU : A ∈ U <;> by_cases hiU : insert i A ∈ U
      · simp [ind, hAU, hiU]
      · simp [ind, hAU, hiU, hfl1]
      · simp [ind, hAU, hiU]; linarith
      · simp [ind, hAU, hiU]
    have hstep2 : ∑ A ∈ mid, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ A),
          (if A ∈ U ∧ insert i A ∉ U then (1 : ℚ) else 0) ≤
        ∑ A : Finset (Fin n), ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ A),
          (if A ∈ U ∧ insert i A ∉ U then (1 : ℚ) else 0) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ mid)
      intro A _ _
      apply sum_nonneg
      intro i _
      split_ifs <;> norm_num
    have hstep3 : (∑ A : Finset (Fin n), ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ A),
          (if A ∈ U ∧ insert i A ∉ U then (1 : ℚ) else 0)) =
        ((∑ i : Fin n, bdryDir U i : Nat) : ℚ) := by
      have hcomm : (∑ A : Finset (Fin n), ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ A),
            (if A ∈ U ∧ insert i A ∉ U then (1 : ℚ) else 0)) =
          ∑ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A),
            (if A ∈ U ∧ insert i A ∉ U then (1 : ℚ) else 0) := by
        have hL : ∀ A : Finset (Fin n),
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ A),
              if A ∈ U ∧ insert i A ∉ U then (1 : ℚ) else 0) =
            ∑ i : Fin n, if i ∉ A ∧ A ∈ U ∧ insert i A ∉ U then (1 : ℚ) else 0 := by
          intro A
          rw [sum_filter]
          apply sum_congr rfl
          intro i _
          by_cases h : i ∉ A <;> simp [h]
        have hR : ∀ i : Fin n,
            (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A),
              if A ∈ U ∧ insert i A ∉ U then (1 : ℚ) else 0) =
            ∑ A : Finset (Fin n), if i ∉ A ∧ A ∈ U ∧ insert i A ∉ U then (1 : ℚ) else 0 := by
          intro i
          rw [sum_filter]
          apply sum_congr rfl
          intro A _
          by_cases h : i ∉ A <;> simp [h]
        simp_rw [hL, hR]
        exact sum_comm
      rw [hcomm, Nat.cast_sum]
      apply sum_congr rfl
      intro i _
      unfold bdryDir
      rw [card_filter, Nat.cast_sum, sum_filter]
      apply sum_congr rfl
      intro A _
      by_cases h : i ∉ A <;> simp [h]
    linarith
  have hS_eq : S = ((n * (n - 1) : Nat) : ℚ) := by
    have hsplit : S =
        (∑ A ∈ mid, ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i ∉ A), fl A.card * ind A) -
        (∑ A ∈ mid, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ A), fl A.card * ind (insert i A)) := by
      unfold S
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro A _
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      ring
    have hOut : (∑ A ∈ mid, ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i ∉ A), fl A.card * ind A) =
        ∑ A ∈ mid, ((n - A.card : Nat) : ℚ) * fl A.card * ind A := by
      apply sum_congr rfl
      intro A _
      have hcard_not : (Finset.univ.filter (fun i : Fin n => i ∉ A)).card = n - A.card := by
        have hcomp : Finset.univ.filter (fun i : Fin n => i ∉ A) = Finset.univ \ A := by
          ext i; simp
        rw [hcomp, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
      rw [sum_const, hcard_not, nsmul_eq_mul]
      ring
    let hiSet := Finset.univ.filter (fun B : Finset (Fin n) => 2 ≤ B.card ∧ B.card ≤ n - 1)
    have hIn : (∑ A ∈ mid, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ A), fl A.card * ind (insert i A)) =
        ∑ B ∈ hiSet, ((B.card : Nat) : ℚ) * fl (B.card - 1) * ind B := by
      let P1 := mid.sigma (fun A => Finset.univ.filter (fun i : Fin n => i ∉ A))
      let P2 := hiSet.sigma (fun B => B)
      have hL : (∑ A ∈ mid, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ A), fl A.card * ind (insert i A)) =
          ∑ p ∈ P1, fl p.1.card * ind (insert p.2 p.1) := by
        rw [sum_sigma]
      have hR : (∑ B ∈ hiSet, ((B.card : Nat) : ℚ) * fl (B.card - 1) * ind B) =
          ∑ p ∈ P2, fl (p.1.card - 1) * ind p.1 := by
        rw [sum_sigma]
        apply sum_congr rfl
        intro B _
        dsimp only
        rw [sum_const, nsmul_eq_mul]
        ring
      rw [hL, hR]
      refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨A, i⟩ hp
        rw [mem_sigma] at hp ⊢
        have ⟨hA1, hA2⟩ := (mem_filter.mp hp.1).2
        dsimp only at hA1 hA2
        have hiA : i ∉ A := (mem_filter.mp hp.2).2
        have hcard : (insert i A).card = A.card + 1 := card_insert_of_notMem hiA
        exact ⟨mem_filter.mpr ⟨mem_univ _, by dsimp only; rw [hcard]; omega, by dsimp only; rw [hcard]; omega⟩,
          mem_insert_self i A⟩
      · intro ⟨A1, i1⟩ hp1 ⟨A2, i2⟩ hp2 heq
        dsimp only at *
        rw [mem_sigma] at hp1 hp2
        have hi1 : i1 ∉ A1 := (mem_filter.mp hp1.2).2
        have hi2 : i2 ∉ A2 := (mem_filter.mp hp2.2).2
        have h1 : insert i1 A1 = insert i2 A2 := congrArg Sigma.fst heq
        have h2 : i1 = i2 := eq_of_heq (Sigma.mk.inj heq).2
        subst h2
        have hA : A1 = A2 := by
          have := congrArg (fun X => X.erase i1) h1
          simpa [erase_insert hi1, erase_insert hi2] using this
        subst hA
        rfl
      · intro ⟨B, i⟩ hp
        rw [mem_sigma] at hp
        have ⟨hB1, hB2⟩ := (mem_filter.mp hp.1).2
        dsimp only at hB1 hB2
        have hiB : i ∈ B := hp.2
        have hcard : (B.erase i).card = B.card - 1 := card_erase_of_mem hiB
        refine ⟨⟨B.erase i, i⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, by dsimp only; rw [hcard]; omega,
          by dsimp only; rw [hcard]; omega⟩,
          mem_filter.mpr ⟨mem_univ _, notMem_erase i B⟩⟩, ?_⟩
        simp [insert_erase hiB]
      · intro ⟨A, i⟩ hp
        rw [mem_sigma] at hp
        have hiA : i ∉ A := (mem_filter.mp hp.2).2
        simp [card_insert_of_notMem hiA]
    let mid2 := Finset.univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card ∧ A.card ≤ n - 2)
    let lv1 := Finset.univ.filter (fun A : Finset (Fin n) => A.card = 1)
    let lvHi := Finset.univ.filter (fun B : Finset (Fin n) => B.card = n - 1)
    have hmid_eq : mid = lv1 ∪ mid2 := by
      ext A
      simp only [mid, lv1, mid2, mem_union, mem_filter, mem_univ, true_and]
      omega
    have hmid_disj : Disjoint lv1 mid2 := by
      rw [disjoint_left]
      intro A h1' h2'
      have := (mem_filter.mp h1').2
      have := (mem_filter.mp h2').2
      omega
    have hhi_eq : hiSet = mid2 ∪ lvHi := by
      ext B
      simp only [hiSet, mid2, lvHi, mem_union, mem_filter, mem_univ, true_and]
      omega
    have hhi_disj : Disjoint mid2 lvHi := by
      rw [disjoint_left]
      intro B h1' h2'
      have := (mem_filter.mp h1').2
      have := (mem_filter.mp h2').2
      omega
    have hmid2_eq :
        ∑ A ∈ mid2, ((n - A.card : Nat) : ℚ) * fl A.card * ind A =
        ∑ B ∈ mid2, ((B.card : Nat) : ℚ) * fl (B.card - 1) * ind B := by
      apply sum_congr rfl
      intro A hA
      have ⟨hc1, hc2⟩ := (mem_filter.mp hA).2
      rw [hfl_cancel A.card hc1 hc2]
    have hlvHi_zero :
        ∑ B ∈ lvHi, ((B.card : Nat) : ℚ) * fl (B.card - 1) * ind B = 0 := by
      apply sum_eq_zero
      intro B hB
      have hcard : B.card = n - 1 := (mem_filter.mp hB).2
      have hcomp_card : (Finset.univ \ B).card = 1 := by
        rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin, hcard]
        omega
      obtain ⟨j, hj⟩ := card_eq_one.mp hcomp_card
      have hBeq : B = Finset.univ.erase j := by
        ext x
        simp only [mem_erase, mem_univ, and_true]
        have hx : x ∈ Finset.univ \ B ↔ x = j := by rw [hj, mem_singleton]
        simp only [mem_sdiff, mem_univ, true_and] at hx
        tauto
      have hBnot : B ∉ U := by rw [hBeq]; exact h2 j
      simp [ind, hBnot]
    have hlv1_eq :
        ∑ A ∈ lv1, ((n - A.card : Nat) : ℚ) * fl A.card * ind A = ((n * (n - 1) : Nat) : ℚ) := by
      have hlv1_img : lv1 = (Finset.univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n))) := by
        ext A
        simp only [lv1, mem_filter, mem_univ, true_and, mem_image]
        rw [card_eq_one]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
      have hinj : Set.InjOn (fun i : Fin n => ({i} : Finset (Fin n)))
          ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
        intro a _ b _ h
        exact singleton_injective h
      rw [hlv1_img, sum_image hinj]
      have hterm : ∀ i : Fin n,
          ((n - ({i} : Finset (Fin n)).card : Nat) : ℚ) * fl ({i} : Finset (Fin n)).card * ind {i} =
          ((n - 1 : Nat) : ℚ) := by
        intro i
        have hpos : ((n - 1 : Nat) : ℚ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
        simp only [card_singleton, fl, Nat.choose_one_right, ind, h1 i, ↓reduceIte, mul_one]
        rw [div_self hpos, mul_one]
      rw [sum_congr rfl (fun i _ => hterm i), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul]
    rw [hsplit, hOut, hIn, hmid_eq, sum_union hmid_disj, hhi_eq, sum_union hhi_disj,
      hlv1_eq, hmid2_eq, hlvHi_zero]
    ring
  have hq : ((n * (n - 1) : Nat) : ℚ) ≤ ((∑ i : Fin n, bdryDir U i : Nat) : ℚ) := by linarith
  exact_mod_cast hq

private lemma two_pow_pred_gt {n : Nat} (hn : 3 ≤ n) : n < 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 2
    · subst hk; norm_num
    · have hk3 : 3 ≤ k := by omega
      have h1 := ih hk3
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
        ring
      simp only [Nat.add_sub_cancel]
      omega

private lemma ovC_indicator_identity {n : Nat} (H : Finset (Finset (Fin n))) (i : Fin n) :
    ovC (fun A => if A ∈ H then 0 else 1) i + H.card =
      2 ^ (n - 1) + (Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A ∧ A ∈ H ∧ insert i A ∈ H)).card := by
  let S0 := Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A)
  have hS0_card : S0.card = 2 ^ (n - 1) := by
    have htot := sum_split_axis i (fun _ : Finset (Fin n) => (1 : Nat))
    change (∑ _A : Finset (Fin n), (1 : Nat)) = ∑ _A ∈ S0, (1 + 1 : Nat) at htot
    simp only [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul, mul_one] at htot
    have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ]
    omega
  have hHcard : H.card = ∑ A ∈ S0, ((if A ∈ H then 1 else 0) + (if insert i A ∈ H then 1 else 0)) := by
    have h1 : H.card = ∑ A : Finset (Fin n), if A ∈ H then 1 else 0 := by simp
    rw [h1, sum_split_axis i]
  have hH2 : (Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A ∧ A ∈ H ∧ insert i A ∈ H)).card =
      ∑ A ∈ S0, if A ∈ H ∧ insert i A ∈ H then 1 else 0 := by
    rw [card_filter, sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : i ∉ A <;> simp [h]
  have hov2 : ovC (fun A => if A ∈ H then 0 else 1) i =
      ∑ A ∈ S0, if A ∉ H ∧ insert i A ∉ H then 1 else 0 := by
    unfold ovC
    apply sum_congr rfl
    intro A _
    by_cases hA : A ∈ H <;> by_cases hiA : insert i A ∈ H <;> simp [hA, hiA]
  rw [hov2, hHcard, hH2, ← hS0_card]
  have : S0.card = ∑ _A ∈ S0, 1 := by simp
  rw [this, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  by_cases hA : A ∈ H <;> by_cases hiA : insert i A ∈ H <;> simp [hA, hiA]

private lemma unit_weights_of_sorted {n : Nat} (hn : 3 ≤ n) (c : Finset (Fin n) → Nat)
    (hmono : ∀ i : Fin n, ∀ A, i ∉ A → c (insert i A) ≤ c A)
    (hsum : ∑ A : Finset (Fin n), c A = 2 ^ n - (n + 1))
    (hov : ∀ i : Fin n, 2 ^ (n - 1) - n ≤ ovC c i) :
    ∀ A : Finset (Fin n), c A ≤ 1 := by
  have hsub := down_mono_subset hmono
  by_contra hnot
  push Not at hnot
  obtain ⟨A0, hA0⟩ := hnot
  have hDpos : 1 ≤ 2 ^ (n - 1) - n := by
    have := two_pow_pred_gt hn; omega
  have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ]
    ring
  let layer : Nat → Finset (Finset (Fin n)) := fun t =>
    Finset.univ.filter (fun A : Finset (Fin n) => t + 1 ≤ c A)
  have hlayer_down : ∀ t A B, A ⊆ B → B ∈ layer t → A ∈ layer t := by
    intro t A B hAB hB
    simp only [layer, mem_filter, mem_univ, true_and] at hB ⊢
    exact le_trans hB (hsub A B hAB)
  let K := c ∅
  have hK2 : 2 ≤ K := le_trans hA0 (hsub ∅ A0 (empty_subset A0))
  have hc_le_K : ∀ A, c A ≤ K := fun A => hsub ∅ A (empty_subset A)
  have hc_eq_sum : ∀ A, c A = ∑ t ∈ Finset.range K, if A ∈ layer t then 1 else 0 := by
    intro A
    have h1 : ∑ t ∈ Finset.range K, (if A ∈ layer t then 1 else 0) =
        ((Finset.range K).filter (fun t => t < c A)).card := by
      rw [card_filter]
      apply sum_congr rfl
      intro t _
      simp only [layer, mem_filter, mem_univ, true_and]
      by_cases h : t < c A <;> simp [h, show t + 1 ≤ c A ↔ t < c A by omega]
    rw [h1]
    have hfilt : (Finset.range K).filter (fun t => t < c A) = Finset.range (c A) := by
      ext t
      simp only [mem_filter, mem_range]
      have := hc_le_K A
      omega
    rw [hfilt, card_range]
  have hsum_layers : ∑ t ∈ Finset.range K, (layer t).card = 2 ^ n - (n + 1) := by
    rw [← hsum]
    conv_rhs => arg 2; ext A; rw [hc_eq_sum A]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    simp
  have hov_layers : ∀ i : Fin n, ovC c i = ∑ t ∈ Finset.range K, ovSet (layer t) i := by
    intro i
    rw [ovC_of_down_mono hmono i]
    conv_lhs => arg 2; ext B; rw [hc_eq_sum B]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    unfold ovSet
    rw [card_filter, sum_filter]
    rw [show layer t = Finset.univ.filter (fun B => B ∈ layer t) by ext B; simp]
    rw [sum_filter]
    apply sum_congr rfl
    intro B _
    by_cases h1 : i ∈ B <;> by_cases h2 : B ∈ layer t <;> simp [h1, h2]
  have hbdry_sum : ∀ i : Fin n,
      ∑ t ∈ Finset.range K, bdryDir (layer t) i + 2 * ovC c i = 2 ^ n - (n + 1) := by
    intro i
    rw [hov_layers i, mul_sum, ← sum_add_distrib, ← hsum_layers]
    apply sum_congr rfl
    intro t _
    exact bdryDir_add_two_ovSet (layer t) (hlayer_down t) i
  have hbdry_le : ∀ i : Fin n, ∑ t ∈ Finset.range K, bdryDir (layer t) i ≤ n - 1 := by
    intro i
    have h1 := hbdry_sum i
    have h2 := hov i
    omega
  have hbdry_total :
      ∑ t ∈ Finset.range K, ∑ i : Fin n, bdryDir (layer t) i ≤ n * (n - 1) := by
    rw [sum_comm]
    calc ∑ i : Fin n, ∑ t ∈ Finset.range K, bdryDir (layer t) i
        ≤ ∑ _i : Fin n, (n - 1) := sum_le_sum (fun i _ => hbdry_le i)
      _ = n * (n - 1) := by simp
  have h0_mem : 0 ∈ Finset.range K := mem_range.mpr (by omega)
  have h1_mem : 1 ∈ Finset.range K := mem_range.mpr (by omega)
  have h01_sub : ({0, 1} : Finset Nat) ⊆ Finset.range K := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have htwo_le :
      (∑ i : Fin n, bdryDir (layer 0) i) + (∑ i : Fin n, bdryDir (layer 1) i) ≤ n * (n - 1) := by
    have hsub_sum := sum_le_sum_of_subset (f := fun t => ∑ i : Fin n, bdryDir (layer t) i) h01_sub
    rw [sum_pair (by decide : (0 : Nat) ≠ 1)] at hsub_sum
    exact le_trans hsub_sum hbdry_total
  have hsing : ∀ i : Fin n, ({i} : Finset (Fin n)) ∈ layer 0 := by
    intro i
    by_contra hni
    simp only [layer, mem_filter, mem_univ, true_and, not_le] at hni
    have hzero : ∀ B : Finset (Fin n), i ∈ B → c B = 0 := by
      intro B hiB
      have hle := hsub {i} B (singleton_subset_iff.mpr hiB)
      omega
    have hov0 : ovC c i = 0 := by
      rw [ovC_of_down_mono hmono i]
      apply sum_eq_zero
      intro B hB
      exact hzero B (mem_filter.mp hB).2
    have := hov i
    omega
  have hcosing : ∀ i : Fin n, (Finset.univ.erase i : Finset (Fin n)) ∉ layer 0 := by
    intro i hmem
    let H := Finset.univ \ layer 0
    have hH_sub : ∀ A ∈ H, i ∈ A := by
      intro A hA
      by_contra hiA
      have hsubA : A ⊆ Finset.univ.erase i := by
        intro x hx
        exact mem_erase.mpr ⟨fun heq => hiA (heq ▸ hx), mem_univ x⟩
      have hA0' : A ∈ layer 0 := hlayer_down 0 A _ hsubA hmem
      exact (mem_sdiff.mp hA).2 hA0'
    have hH_e0 : (Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A ∧ A ∈ H ∧ insert i A ∈ H)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro A _ ⟨hiA, hAH, _⟩
      exact hiA (hH_sub A hAH)
    have hU0_ov : ovSet (layer 0) i = ovC (fun A => if A ∈ H then 0 else 1) i := by
      have hmono0 : ∀ j : Fin n, ∀ A, j ∉ A →
          (if insert j A ∈ H then (0 : Nat) else 1) ≤ (if A ∈ H then 0 else 1) := by
        intro j A _
        by_cases h1' : insert j A ∈ H
        · simp [h1']
        · have h1m : insert j A ∈ layer 0 := by
            simp only [H, mem_sdiff, mem_univ, true_and, not_not] at h1'
            exact h1'
          have h0m : A ∈ layer 0 := hlayer_down 0 A (insert j A) (subset_insert j A) h1m
          have h0' : A ∉ H := by simp [H, h0m]
          simp [h1', h0']
      rw [ovC_of_down_mono hmono0 i]
      unfold ovSet
      rw [card_filter]
      have h1' : ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => i ∈ B),
            (if B ∈ H then 0 else 1) =
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => i ∈ B),
            if B ∈ layer 0 then 1 else 0 := by
        apply sum_congr rfl
        intro B _
        by_cases hB : B ∈ layer 0 <;> simp [H, hB]
      rw [h1', ← sum_filter, ← sum_filter]
      congr 1
      ext B
      simp only [mem_filter, mem_univ, true_and]
      tauto
    have hU0_id := ovC_indicator_identity H i
    rw [← hU0_ov, hH_e0, Nat.add_zero] at hU0_id
    have hHcard : H.card = 2 ^ n - (layer 0).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_finset, Fintype.card_fin]
    have hE_def : (layer 0).card + ∑ t ∈ (Finset.range K).erase 0, (layer t).card = 2 ^ n - (n + 1) := by
      rw [← hsum_layers, ← add_sum_erase (Finset.range K) (fun t => (layer t).card) h0_mem]
    have hE_ov : 2 * ∑ t ∈ (Finset.range K).erase 0, ovSet (layer t) i ≤
        ∑ t ∈ (Finset.range K).erase 0, (layer t).card := by
      rw [mul_sum]
      apply sum_le_sum
      intro t _
      have := bdryDir_add_two_ovSet (layer t) (hlayer_down t) i
      omega
    have hE_pos : 1 ≤ ∑ t ∈ (Finset.range K).erase 0, (layer t).card := by
      have h1e : 1 ∈ (Finset.range K).erase 0 := mem_erase.mpr ⟨by decide, h1_mem⟩
      have h1le := single_le_sum (f := fun t => (layer t).card) (fun _ _ => Nat.zero_le _) h1e
      have hemp : ∅ ∈ layer 1 := by
        simp only [layer, mem_filter, mem_univ, true_and]
        exact hK2
      have hpos1 : 1 ≤ (layer 1).card := Finset.one_le_card.mpr ⟨∅, hemp⟩
      omega
    have hov_split : ovC c i = ovSet (layer 0) i + ∑ t ∈ (Finset.range K).erase 0, ovSet (layer t) i := by
      rw [hov_layers i, ← add_sum_erase _ _ h0_mem]
    have hD_le := hov i
    have hU0_le : (layer 0).card ≤ 2 ^ n := by
      calc (layer 0).card ≤ (Finset.univ : Finset (Finset (Fin n))).card := card_le_card (subset_univ _)
        _ = 2 ^ n := by simp
    omega
  have hbdry0 : n * (n - 1) ≤ ∑ i : Fin n, bdryDir (layer 0) i :=
    boundary_ge_n_mul_pred hn (layer 0) hsing hcosing
  have hbdry1 : 1 ≤ ∑ i : Fin n, bdryDir (layer 1) i := by
    have hne1 : (layer 1).Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, hK2⟩⟩
    have huniv_not : (Finset.univ : Finset (Fin n)) ∉ layer 1 := by
      intro hu
      have hu0 : (Finset.univ : Finset (Fin n)) ∈ layer 0 := by
        simp only [layer, mem_filter, mem_univ, true_and] at hu ⊢
        omega
      have hi0 : (Finset.univ.erase ⟨0, by omega⟩ : Finset (Fin n)) ∈ layer 0 :=
        hlayer_down 0 _ _ (erase_subset _ _) hu0
      exact hcosing ⟨0, by omega⟩ hi0
    obtain ⟨A, hA, hAmax⟩ := (layer 1).exists_max_image Finset.card hne1
    have hne_univ : A ≠ Finset.univ := fun heq => huniv_not (heq ▸ hA)
    have hnot_sub : ¬ Finset.univ ⊆ A := fun hsub' => hne_univ (Subset.antisymm (subset_univ A) hsub')
    obtain ⟨i, _, hiA⟩ := not_subset.mp hnot_sub
    have hins_not : insert i A ∉ layer 1 := by
      intro hins
      have hle := hAmax (insert i A) hins
      rw [card_insert_of_notMem hiA] at hle
      omega
    have hpos_i : 1 ≤ bdryDir (layer 1) i :=
      Finset.one_le_card.mpr ⟨A, mem_filter.mpr ⟨mem_univ A, hiA, hA, hins_not⟩⟩
    exact le_trans hpos_i (single_le_sum (f := fun j => bdryDir (layer 1) j)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  omega

private lemma injective_of_overlap {n : Nat} (hn : 3 ≤ n) (row : Fin (2 ^ n - (n + 1)) → Finset (Fin n))
    (hov : ∀ i : Fin n, 2 ^ (n - 1) - n ≤ ovC (mult row) i) :
    Function.Injective row := by
  obtain ⟨hsum, hov', hle1, hmono⟩ := sortUpTo_props n le_rfl (mult row)
  have hunit' : ∀ A, sortUpTo n le_rfl (mult row) A ≤ 1 :=
    unit_weights_of_sorted hn _
      (fun i A hiA => hmono i i.isLt A hiA)
      (hsum.trans (sum_mult row))
      (fun i => le_trans (hov i) (hov' i))
  have hunit : ∀ A, mult row A ≤ 1 := hle1 hunit'
  intro k1 k2 heq
  by_contra hne
  have hsub : ({k1, k2} : Finset (Fin (2 ^ n - (n + 1)))) ⊆
      Finset.univ.filter (fun k => row k = row k1) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
    · exact mem_filter.mpr ⟨mem_univ _, heq.symm⟩
  have hcard := card_le_card hsub
  rw [card_pair hne] at hcard
  have := hunit (row k1)
  unfold mult at this
  omega

end Combinatorics

section Tree

private def adjEdge {n : Nat} (a b : Fin n → Finset (Fin n)) (E : Finset (Fin n))
    (u v : Finset (Fin n)) : Prop :=
  ∃ r ∈ E, (u = a r ∧ v = b r) ∨ (u = b r ∧ v = a r)

private def reach {n : Nat} (a b : Fin n → Finset (Fin n)) (E : Finset (Fin n)) :
    Finset (Fin n) → Finset (Fin n) → Prop :=
  Relation.ReflTransGen (adjEdge a b E)

private lemma reach_symm {n : Nat} {a b : Fin n → Finset (Fin n)} {E : Finset (Fin n)}
    {u v : Finset (Fin n)} (h : reach a b E u v) : reach a b E v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail v w _ hstep ih =>
    obtain ⟨r, hr, hst⟩ := hstep
    have hrev : adjEdge a b E w v := ⟨r, hr, by
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩⟩
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hrev) ih

private lemma reach_same_bit {n : Nat} {a b : Fin n → Finset (Fin n)}
    (hab : ∀ r : Fin n, r ∉ a r ∧ b r = insert r (a r))
    {E : Finset (Fin n)} {r : Fin n} (hr : r ∉ E)
    {u v : Finset (Fin n)} (h : reach a b E u v) : r ∈ u ↔ r ∈ v := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih =>
    obtain ⟨s, hs, hst⟩ := hstep
    have hne : r ≠ s := fun heq => hr (heq ▸ hs)
    have hbit : r ∈ a s ↔ r ∈ b s := by
      rw [(hab s).2, mem_insert]
      simp [hne]
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ih.trans hbit
    · exact ih.trans hbit.symm

private lemma reach_in_H {n : Nat} {H : Finset (Finset (Fin n))} {a b : Fin n → Finset (Fin n)}
    (haH : ∀ r, a r ∈ H) (hbH : ∀ r, b r ∈ H) {E : Finset (Fin n)}
    {u v : Finset (Fin n)} (hu : u ∈ H) (h : reach a b E u v) : v ∈ H := by
  induction h with
  | refl => exact hu
  | tail _ hstep _ =>
    obtain ⟨r, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep
    · exact hbH r
    · exact haH r

private lemma reach_insert_iff {n : Nat} {a b : Fin n → Finset (Fin n)}
    {E : Finset (Fin n)} {r : Fin n} {u v : Finset (Fin n)} :
    reach a b (insert r E) u v ↔
      reach a b E u v ∨
      ((reach a b E u (a r) ∨ reach a b E u (b r)) ∧
       (reach a b E (a r) v ∨ reach a b E (b r) v)) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨s, hs, hst⟩ := hstep
      rw [mem_insert] at hs
      rcases hs with rfl | hsE
      · rcases ih with hE | ⟨hL, _⟩
        · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨Or.inl hE, Or.inr Relation.ReflTransGen.refl⟩
          · exact Or.inr ⟨Or.inr hE, Or.inl Relation.ReflTransGen.refl⟩
        · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨hL, Or.inr Relation.ReflTransGen.refl⟩
          · exact Or.inr ⟨hL, Or.inl Relation.ReflTransGen.refl⟩
      · have h1 : reach a b E _ _ := Relation.ReflTransGen.single ⟨s, hsE, hst⟩
        rcases ih with hE | ⟨hL, hR⟩
        · exact Or.inl (Relation.ReflTransGen.trans hE h1)
        · exact Or.inr ⟨hL, hR.imp (fun h => Relation.ReflTransGen.trans h h1)
            (fun h => Relation.ReflTransGen.trans h h1)⟩
  · intro h
    have hsub : ∀ x y, reach a b E x y → reach a b (insert r E) x y := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        obtain ⟨s, hs, hst⟩ := hstep
        exact Relation.ReflTransGen.tail ih ⟨s, mem_insert_of_mem hs, hst⟩
    have hab : reach a b (insert r E) (a r) (b r) :=
      Relation.ReflTransGen.single ⟨r, mem_insert_self r E, Or.inl ⟨rfl, rfl⟩⟩
    have hba : reach a b (insert r E) (b r) (a r) :=
      Relation.ReflTransGen.single ⟨r, mem_insert_self r E, Or.inr ⟨rfl, rfl⟩⟩
    rcases h with hE | ⟨hL, hR⟩
    · exact hsub _ _ hE
    · rcases hL with hLa | hLb <;> rcases hR with hRa | hRb
      · exact Relation.ReflTransGen.trans (hsub _ _ hLa) (hsub _ _ hRa)
      · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.trans (hsub _ _ hLa) hab) (hsub _ _ hRb)
      · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.trans (hsub _ _ hLb) hba) (hsub _ _ hRa)
      · exact Relation.ReflTransGen.trans (hsub _ _ hLb) (hsub _ _ hRb)

private lemma connected_of_distinct_axes {n : Nat} (H : Finset (Finset (Fin n)))
    (hcard : H.card = n + 1) (a b : Fin n → Finset (Fin n))
    (haH : ∀ r, a r ∈ H) (hbH : ∀ r, b r ∈ H)
    (hab : ∀ r : Fin n, r ∉ a r ∧ b r = insert r (a r)) :
    ∀ u ∈ H, ∀ v ∈ H, reach a b Finset.univ u v := by
  classical
  let compOf : Finset (Fin n) → Finset (Fin n) → Finset (Finset (Fin n)) :=
    fun E u => H.filter (fun v => reach a b E u v)
  let comps : Finset (Fin n) → Finset (Finset (Finset (Fin n))) :=
    fun E => H.image (compOf E)
  have hcomp_eq : ∀ E u v, u ∈ H → v ∈ H → (compOf E u = compOf E v ↔ reach a b E u v) := by
    intro E u v hu hv
    constructor
    · intro heq
      have : v ∈ compOf E u := by rw [heq]; exact mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩
      exact (mem_filter.mp this).2
    · intro hr
      ext w
      simp only [compOf, mem_filter]
      constructor
      · rintro ⟨hw, huw⟩; exact ⟨hw, Relation.ReflTransGen.trans (reach_symm hr) huw⟩
      · rintro ⟨hw, hvw⟩; exact ⟨hw, Relation.ReflTransGen.trans hr hvw⟩
  have hcard_comps : ∀ E : Finset (Fin n), (comps E).card + E.card = H.card := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      have h0 : comps ∅ = H.image (fun u => ({u} : Finset (Finset (Fin n)))) := by
        ext C
        simp only [comps, compOf, mem_image]
        constructor
        · rintro ⟨u, hu, rfl⟩
          refine ⟨u, hu, ?_⟩
          ext v
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro rfl; exact ⟨hu, Relation.ReflTransGen.refl⟩
          · rintro ⟨_, hr⟩
            cases hr with
            | refl => rfl
            | tail _ hstep => obtain ⟨r, hr', _⟩ := hstep; exact False.elim (notMem_empty r hr')
        · rintro ⟨u, hu, rfl⟩
          refine ⟨u, hu, ?_⟩
          ext v
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨_, hr⟩
            cases hr with
            | refl => rfl
            | tail _ hstep => obtain ⟨r, hr', _⟩ := hstep; exact False.elim (notMem_empty r hr')
          · rintro rfl; exact ⟨hu, Relation.ReflTransGen.refl⟩
      rw [h0, card_image_of_injective _ singleton_injective, card_empty, Nat.add_zero]
    | @insert r E hr ih =>
      let Ca := compOf E (a r)
      let Cb := compOf E (b r)
      have hnotab : ¬ reach a b E (a r) (b r) := by
        intro h
        have hbit := reach_same_bit hab hr h
        have h1 : r ∉ a r := (hab r).1
        have h2 : r ∈ b r := by rw [(hab r).2]; exact mem_insert_self r _
        exact h1 (hbit.mpr h2)
      have hCa_mem : Ca ∈ comps E := mem_image_of_mem _ (haH r)
      have hCb_mem : Cb ∈ comps E := mem_image_of_mem _ (hbH r)
      have hCa_ne_Cb : Ca ≠ Cb := fun h => hnotab ((hcomp_eq E (a r) (b r) (haH r) (hbH r)).mp h)
      have hCb_mem_er : Cb ∈ (comps E).erase Ca := mem_erase.mpr ⟨hCa_ne_Cb.symm, hCb_mem⟩
      have hCab_not : Ca ∪ Cb ∉ ((comps E).erase Ca).erase Cb := by
        intro hmem
        have hmem1 := mem_of_mem_erase (mem_of_mem_erase hmem)
        obtain ⟨u, hu, heq⟩ := mem_image.mp hmem1
        have ha_in : a r ∈ compOf E u := by
          rw [heq]; exact mem_union_left Cb (mem_filter.mpr ⟨haH r, Relation.ReflTransGen.refl⟩)
        have hru : reach a b E u (a r) := (mem_filter.mp ha_in).2
        have hcu : compOf E u = Ca := (hcomp_eq E u (a r) hu (haH r)).mpr hru
        have hne_Ca : Ca ∪ Cb ≠ Ca := (mem_erase.mp (mem_of_mem_erase hmem)).1
        exact hne_Ca (heq.symm.trans hcu)
      have hcomps_eq : comps (insert r E) = insert (Ca ∪ Cb) (((comps E).erase Ca).erase Cb) := by
        ext C
        simp only [comps, mem_image, mem_insert, mem_erase]
        constructor
        · rintro ⟨u, hu, rfl⟩
          by_cases hreach : reach a b E u (a r) ∨ reach a b E u (b r)
          · left
            ext w
            simp only [compOf, Ca, Cb, mem_filter, mem_union, reach_insert_iff]
            constructor
            · rintro ⟨hw, h1 | ⟨_, hR⟩⟩
              · rcases hreach with hua | hub
                · exact Or.inl ⟨hw, Relation.ReflTransGen.trans (reach_symm hua) h1⟩
                · exact Or.inr ⟨hw, Relation.ReflTransGen.trans (reach_symm hub) h1⟩
              · rcases hR with haw | hbw
                · exact Or.inl ⟨hw, haw⟩
                · exact Or.inr ⟨hw, hbw⟩
            · rintro (⟨hw, haw⟩ | ⟨hw, hbw⟩)
              · exact ⟨hw, Or.inr ⟨hreach, Or.inl haw⟩⟩
              · exact ⟨hw, Or.inr ⟨hreach, Or.inr hbw⟩⟩
          · right
            have hsame : compOf (insert r E) u = compOf E u := by
              ext w
              simp only [compOf, mem_filter, reach_insert_iff]
              tauto
            rw [hsame]
            refine ⟨fun h => hreach (Or.inr ((hcomp_eq E u (b r) hu (hbH r)).mp h)),
              fun h => hreach (Or.inl ((hcomp_eq E u (a r) hu (haH r)).mp h)),
              u, hu, rfl⟩
        · rintro (rfl | ⟨hneB, hneA, u, hu, rfl⟩)
          · refine ⟨a r, haH r, ?_⟩
            ext w
            simp only [compOf, Ca, Cb, mem_filter, mem_union, reach_insert_iff]
            constructor
            · rintro ⟨hw, h⟩
              rcases h with haw | ⟨_, haw | hbw⟩
              · exact Or.inl ⟨hw, haw⟩
              · exact Or.inl ⟨hw, haw⟩
              · exact Or.inr ⟨hw, hbw⟩
            · rintro (⟨hw, haw⟩ | ⟨hw, hbw⟩)
              · exact ⟨hw, Or.inl haw⟩
              · exact ⟨hw, Or.inr ⟨Or.inl Relation.ReflTransGen.refl, Or.inr hbw⟩⟩
          · refine ⟨u, hu, ?_⟩
            have hnot1 : ¬ (reach a b E u (a r) ∨ reach a b E u (b r)) := by
              rintro (h1 | h2)
              · exact hneA ((hcomp_eq E u (a r) hu (haH r)).mpr h1)
              · exact hneB ((hcomp_eq E u (b r) hu (hbH r)).mpr h2)
            ext w
            simp only [compOf, mem_filter, reach_insert_iff]
            tauto
      rw [hcomps_eq, card_insert_of_notMem hCab_not, card_erase_of_mem hCb_mem_er,
        card_erase_of_mem hCa_mem, card_insert_of_notMem hr]
      have hge2 : 2 ≤ (comps E).card := by
        have hsub2 : ({Ca, Cb} : Finset (Finset (Finset (Fin n)))) ⊆ comps E := by
          intro X hX; simp only [mem_insert, mem_singleton] at hX; rcases hX with rfl | rfl <;> assumption
        have := card_le_card hsub2
        rwa [card_pair hCa_ne_Cb] at this
      omega
  have huniv_card : (comps Finset.univ).card = 1 := by
    have h := hcard_comps Finset.univ
    simp only [card_univ, Fintype.card_fin] at h
    omega
  intro u hu v hv
  obtain ⟨C0, hC0⟩ := card_eq_one.mp huniv_card
  have huC : compOf Finset.univ u = C0 := mem_singleton.mp (hC0 ▸ mem_image_of_mem _ hu)
  have hvC : compOf Finset.univ v = C0 := mem_singleton.mp (hC0 ▸ mem_image_of_mem _ hv)
  exact (hcomp_eq Finset.univ u v hu hv).mp (huC.trans hvC.symm)

private lemma exists_crossing_edge {n : Nat} {a b : Fin n → Finset (Fin n)}
    {V : Finset (Finset (Fin n))} {u v : Finset (Fin n)}
    (hu : u ∈ V) (hv : v ∉ V) (hreach : reach a b Finset.univ u v) :
    ∃ r : Fin n, (a r ∈ V ∧ b r ∉ V) ∨ (b r ∈ V ∧ a r ∉ V) := by
  induction hreach with
  | refl => exact False.elim (hv hu)
  | @tail y z hyz hstep ih =>
    by_cases hy : y ∈ V
    · obtain ⟨r, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep
      · exact ⟨r, Or.inl ⟨hy, hv⟩⟩
      · exact ⟨r, Or.inr ⟨hy, hv⟩⟩
    · exact ih hy

private structure TreePrefix (n : Nat) (H : Finset (Finset (Fin n))) (k : Nat) where
  hs : Fin (k + 1) → Finset (Fin n)
  ax : Fin k → Fin n
  hs_inj : Function.Injective hs
  hs_mem : ∀ j, hs j ∈ H
  ax_inj : Function.Injective ax
  step : ∀ i : Fin k, ∃ j : Fin (k + 1), j.val < i.succ.val ∧ hs i.succ = flip (ax i) (hs j)

private lemma exists_tree_ordering {n : Nat} (H : Finset (Finset (Fin n)))
    (hcard : H.card = n + 1) (a b : Fin n → Finset (Fin n))
    (haH : ∀ r, a r ∈ H) (hbH : ∀ r, b r ∈ H)
    (hab : ∀ r : Fin n, r ∉ a r ∧ b r = insert r (a r)) :
    ∃ (hole : Fin (n + 1) → Finset (Fin n)) (axis : Equiv.Perm (Fin n)),
      Function.Injective hole ∧
      (∀ A, (∃ j, hole j = A) ↔ A ∈ H) ∧
      ∀ i : Fin n, ∃ j : Fin (n + 1), j.val < i.succ.val ∧
        hole i.succ = flip (axis i) (hole j) := by
  have hconn := connected_of_distinct_axes H hcard a b haH hbH hab
  have hbuild : ∀ k (hk : k ≤ n),
      ∃ T : TreePrefix n H k, ∀ i : Fin k, a (T.ax i) ∈ Finset.univ.image T.hs ∧
        b (T.ax i) ∈ Finset.univ.image T.hs := by
    intro k
    induction k with
    | zero =>
      intro _
      have hne : H.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v0, hv0⟩ := hne
      refine ⟨⟨fun _ => v0, fun i => Fin.elim0 i, fun x y _ => Fin.ext (by omega),
        fun _ => hv0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨T, hTends⟩ := ih (Nat.le_of_succ_le hk)
      let V := Finset.univ.image T.hs
      have hVsub : V ⊆ H := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := mem_image.mp hx
        exact T.hs_mem j
      have hVcard : V.card = k + 1 := by
        rw [card_image_of_injective _ T.hs_inj, card_univ, Fintype.card_fin]
      have hdiff_ne : (H \ V).Nonempty := by
        rw [← Finset.card_pos, card_sdiff_of_subset hVsub, hcard, hVcard]
        omega
      obtain ⟨v1, hv1⟩ := hdiff_ne
      have hv1H : v1 ∈ H := (mem_sdiff.mp hv1).1
      have hv1notV : v1 ∉ V := (mem_sdiff.mp hv1).2
      have hv0V : T.hs 0 ∈ V := mem_image_of_mem _ (mem_univ 0)
      obtain ⟨r, hr⟩ := exists_crossing_edge hv0V hv1notV (hconn (T.hs 0) (T.hs_mem 0) v1 hv1H)
      have hr_fresh : ∀ i : Fin k, T.ax i ≠ r := by
        intro i heq
        subst heq
        have ⟨haV, hbV⟩ := hTends i
        rcases hr with ⟨_, hnb⟩ | ⟨_, hna⟩
        · exact hnb hbV
        · exact hna haV
      have hflip_ab : b r = flip r (a r) ∧ a r = flip r (b r) := by
        have h1 : flip r (a r) = b r := by
          unfold flip; simp [(hab r).1, (hab r).2]
        exact ⟨h1.symm, by rw [← h1, flip_invol]⟩
      have hex_step : ∃ u ∈ V, ∃ w ∈ H, w ∉ V ∧ w = flip r u ∧
          (a r ∈ insert w V ∧ b r ∈ insert w V) := by
        rcases hr with ⟨haV, hbnotV⟩ | ⟨hbV, hanotV⟩
        · exact ⟨a r, haV, b r, hbH r, hbnotV, hflip_ab.1,
            mem_insert_of_mem haV, mem_insert_self _ V⟩
        · exact ⟨b r, hbV, a r, haH r, hanotV, hflip_ab.2,
            mem_insert_self _ V, mem_insert_of_mem hbV⟩
      obtain ⟨u, huV, w, hwH, hwnotV, hwflip, har_in, hbr_in⟩ := hex_step
      obtain ⟨j0, _, rfl⟩ := mem_image.mp huV
      let hs' : Fin (k + 2) → Finset (Fin n) := Fin.snoc T.hs w
      let ax' : Fin (k + 1) → Fin n := Fin.snoc T.ax r
      have hV' : Finset.univ.image hs' = insert w V := by
        ext x
        simp only [mem_image, mem_univ, true_and, mem_insert, V]
        constructor
        · rintro ⟨j, rfl⟩
          refine Fin.lastCases ?_ ?_ j
          · left; simp [hs']
          · intro j'; right; exact ⟨j', by simp [hs']⟩
        · rintro (rfl | ⟨j', rfl⟩)
          · exact ⟨Fin.last (k + 1), by simp [hs']⟩
          · exact ⟨j'.castSucc, by simp [hs']⟩
      have hs'_inj : Function.Injective hs' := by
        intro x y
        refine Fin.lastCases ?_ ?_ x <;> refine Fin.lastCases ?_ ?_ y
        · intro _; rfl
        · intro y' heq
          simp only [hs', Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact False.elim (hwnotV (heq ▸ mem_image_of_mem _ (mem_univ y')))
        · intro x' heq
          simp only [hs', Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact False.elim (hwnotV (heq.symm ▸ mem_image_of_mem _ (mem_univ x')))
        · intro x' y' heq
          simp only [hs', Fin.snoc_castSucc] at heq
          exact congrArg Fin.castSucc (T.hs_inj heq)
      have hs'_mem : ∀ j, hs' j ∈ H := by
        intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [hs'] using hwH
        · intro j'; simpa [hs'] using T.hs_mem j'
      have ax'_inj : Function.Injective ax' := by
        intro x y
        refine Fin.lastCases ?_ ?_ x <;> refine Fin.lastCases ?_ ?_ y
        · intro _; rfl
        · intro y' heq
          simp only [ax', Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact False.elim (hr_fresh y' heq.symm)
        · intro x' heq
          simp only [ax', Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact False.elim (hr_fresh x' heq)
        · intro x' y' heq
          simp only [ax', Fin.snoc_castSucc] at heq
          exact congrArg Fin.castSucc (T.ax_inj heq)
      have hstep' : ∀ i : Fin (k + 1), ∃ j : Fin (k + 2), j.val < i.succ.val ∧
          hs' i.succ = flip (ax' i) (hs' j) := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · refine ⟨j0.castSucc, ?_, ?_⟩
          · simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]; have := j0.isLt; omega
          · have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
            rw [hlast]
            simp only [hs', ax', Fin.snoc_last, Fin.snoc_castSucc]
            exact hwflip
        · intro i'
          obtain ⟨j, hjlt, hjeq⟩ := T.step i'
          refine ⟨j.castSucc, ?_, ?_⟩
          · simp only [Fin.val_castSucc, Fin.val_succ] at hjlt ⊢; exact hjlt
          · have hcs : i'.castSucc.succ = i'.succ.castSucc := by ext; simp
            rw [hcs]
            simp only [hs', ax', Fin.snoc_castSucc]
            exact hjeq
      refine ⟨⟨hs', ax', hs'_inj, hs'_mem, ax'_inj, hstep'⟩, ?_⟩
      intro i
      rw [hV']
      refine Fin.lastCases ?_ ?_ i
      · simp only [ax', Fin.snoc_last]; exact ⟨har_in, hbr_in⟩
      · intro i'
        simp only [ax', Fin.snoc_castSucc]
        exact ⟨mem_insert_of_mem (hTends i').1, mem_insert_of_mem (hTends i').2⟩
  obtain ⟨T, _⟩ := hbuild n le_rfl
  have hbij : Function.Bijective T.ax := Finite.injective_iff_bijective.mp T.ax_inj
  let axis : Equiv.Perm (Fin n) := Equiv.ofBijective T.ax hbij
  have himg : Finset.univ.image T.hs = H := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      exact T.hs_mem j
    · rw [card_image_of_injective _ T.hs_inj, card_univ, Fintype.card_fin, hcard]
  have hiff : ∀ A, A ∈ Finset.univ.image T.hs ↔ A ∈ H := fun A => by rw [himg]
  refine ⟨T.hs, axis, T.hs_inj, ?_, ?_⟩
  · intro A
    rw [← hiff A, mem_image]
    simp
  · intro i
    exact T.step i

end Tree

section Circuits

private lemma gateOp_eval_mono {op : GateOp} (hop : op = GateOp.and ∨ op = GateOp.or)
    {xs ys : List Bool} (h : ∀ i, xs.getD i false ≤ ys.getD i false) (hlen : xs.length = ys.length) :
    op.eval xs ≤ op.eval ys := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, Bool.le_iff_imp, List.all_eq_true, id_eq]
    intro hall b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hxi : i < xs.length := by omega
    have hx := hall xs[i] (List.getElem_mem hxi)
    have hle := h i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxi, List.getElem?_eq_getElem hi,
      Option.getD_some] at hle
    exact Bool.le_iff_imp.mp hle hx
  · simp only [GateOp.eval, Bool.le_iff_imp, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hb
    have hyi : i < ys.length := by omega
    have hle := h i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hyi,
      Option.getD_some, hbi] at hle
    exact ⟨ys[i], List.getElem_mem hyi, Bool.le_iff_imp.mp hle rfl⟩

private lemma foldl_wires_len (gs : List Gate) (x : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
      x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma foldl_wires_mono (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (x y : List Bool) (hxy : ∀ j, x.getD j false ≤ y.getD j false) (hlen : x.length = y.length) :
    ∀ j, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD j false ≤
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) y).getD j false := by
  induction gs generalizing x y with
  | nil => exact hxy
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hg : g.op = GateOp.and ∨ g.op = GateOp.or := by
      have := (hmono g List.mem_cons_self).1
      simpa using this
    have hval : g.op.eval (g.inputs.map fun i => x.getD i false) ≤
        g.op.eval (g.inputs.map fun i => y.getD i false) := by
      apply gateOp_eval_mono hg
      · intro k
        by_cases hk : k < g.inputs.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
          exact hxy g.inputs[k]
        · have hge : g.inputs.length ≤ k := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_none hge, Option.map_none, Option.getD_none, le_refl]
      · simp
    apply ih (fun g' hg' => hmono g' (List.mem_cons_of_mem g hg'))
    · intro j
      by_cases hj : j < x.length
      · have hjy : j < y.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
          List.getElem?_append_left hjy]
        exact hxy j
      · by_cases hj2 : j = x.length
        · subst hj2
          have hx' : (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]).getD x.length false =
              g.op.eval (g.inputs.map fun i => x.getD i false) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          have hy' : (y ++ [g.op.eval (g.inputs.map fun i => y.getD i false)]).getD x.length false =
              g.op.eval (g.inputs.map fun i => y.getD i false) := by
            rw [hlen]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          rw [hx', hy']
          exact hval
        · have hge1 : (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]).length ≤ j := by
            rw [List.length_append, List.length_singleton]; omega
          have hge2 : (y ++ [g.op.eval (g.inputs.map fun i => y.getD i false)]).length ≤ j := by
            rw [List.length_append, List.length_singleton, ← hlen]; omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
    · simp [hlen]

private lemma wires_mono (C : Circuit) (hmono : Monotone2 C) (x y : List Bool)
    (hxy : ∀ j, x.getD j false ≤ y.getD j false) (hlen : x.length = y.length) :
    ∀ j, (C.wires x).getD j false ≤ (C.wires y).getD j false :=
  foldl_wires_mono C.gates hmono x y hxy hlen

private lemma foldl_wires_prefix (gs1 gs2 : List Gate) (x : List Bool) (j : Nat)
    (hj : j < x.length + gs1.length) :
    ((gs1 ++ gs2).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD j false =
    (gs1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD j false := by
  rw [List.foldl_append]
  generalize h1 : gs1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x = w1
  have hw1 : j < w1.length := by rw [← h1, foldl_wires_len]; exact hj
  clear h1 hj gs1
  induction gs2 generalizing w1 with
  | nil => rfl
  | cons g gs2 ih =>
    simp only [List.foldl_cons]
    have hw2 : j < (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [ih _ hw2]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hw1]

private lemma foldl_wires_last (gs : List Gate) (g : Gate) (x : List Bool) :
    ((gs ++ [g]).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD
      (x.length + gs.length) false =
    g.op.eval (g.inputs.map fun i =>
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD i false) := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize h1 : gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x = w1
  have hlen : w1.length = x.length + gs.length := by rw [← h1, foldl_wires_len]
  simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private def appendGate (op : GateOp) (n0 : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  (gs ++ [⟨op, [a, b]⟩], n0 + gs.length)

private def chainAnd (n0 : Nat) : List Gate → Nat → List Nat → List Gate × Nat
  | gs, acc, [] => (gs, acc)
  | gs, acc, w :: ws =>
    let p := appendGate GateOp.and n0 gs acc w
    chainAnd n0 p.1 p.2 ws

private lemma appendGate_inv {op : GateOp} (hop : op = GateOp.and ∨ op = GateOp.or)
    (n0 : Nat) (gs : List Gate) (a b : Nat)
    (hmono : Monotone2 ⟨gs, 0⟩) (hrb : ReadsBack n0 ⟨gs, 0⟩)
    (ha : a < n0 + gs.length) (hb : b < n0 + gs.length) :
    let p := appendGate op n0 gs a b
    Monotone2 ⟨p.1, 0⟩ ∧ ReadsBack n0 ⟨p.1, 0⟩ ∧ p.2 < n0 + p.1.length ∧
    (∃ ext, p.1 = gs ++ ext) ∧
    (∀ x : List Bool, x.length = n0 →
      (Circuit.wires ⟨p.1, 0⟩ x).getD p.2 false =
      op.eval [(Circuit.wires ⟨gs, 0⟩ x).getD a false, (Circuit.wires ⟨gs, 0⟩ x).getD b false]) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ⟨[⟨op, [a, b]⟩], rfl⟩, ?_⟩
  · intro g hg
    simp only [appendGate, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hmono g hg
    · exact ⟨by rcases hop with rfl | rfl <;> simp, by simp⟩
  · intro j hj i hi
    simp only [appendGate, gateAt, List.length_append, List.length_singleton] at hj hi
    by_cases hjl : j < gs.length
    · have hget : (gs ++ [(⟨op, [a, b]⟩ : Gate)]).getD j (⟨GateOp.or, []⟩ : Gate) =
          gs.getD j (⟨GateOp.or, []⟩ : Gate) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl]
      rw [hget] at hi
      exact hrb j hjl i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      have hget : (gs ++ [(⟨op, [a, b]⟩ : Gate)]).getD gs.length (⟨GateOp.or, []⟩ : Gate) =
          (⟨op, [a, b]⟩ : Gate) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
      rw [hget] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> assumption
  · simp only [appendGate, List.length_append, List.length_singleton]; omega
  · intro x hx
    simp only [appendGate, Circuit.wires]
    rw [← hx, foldl_wires_last]
    rfl

private lemma list_all_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma list_any_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma chainAnd_inv (n0 : Nat) (ws : List Nat) (gs : List Gate) (acc : Nat)
    (hmono : Monotone2 ⟨gs, 0⟩) (hrb : ReadsBack n0 ⟨gs, 0⟩)
    (hacc : acc < n0 + gs.length) (hws : ∀ w ∈ ws, w < n0 + gs.length) :
    let p := chainAnd n0 gs acc ws
    Monotone2 ⟨p.1, 0⟩ ∧ ReadsBack n0 ⟨p.1, 0⟩ ∧ p.2 < n0 + p.1.length ∧
    (∃ ext, p.1 = gs ++ ext) ∧
    (∀ x : List Bool, x.length = n0 →
      (Circuit.wires ⟨p.1, 0⟩ x).getD p.2 false =
      ((Circuit.wires ⟨gs, 0⟩ x).getD acc false &&
        ws.all (fun w => (Circuit.wires ⟨gs, 0⟩ x).getD w false))) := by
  dsimp only
  induction ws generalizing gs acc with
  | nil =>
    dsimp only [chainAnd]
    refine ⟨hmono, hrb, hacc, ⟨[], by simp⟩, fun x _ => by simp⟩
  | cons w ws ih =>
    dsimp only [chainAnd]
    have hw : w < n0 + gs.length := hws w List.mem_cons_self
    have hstep := appendGate_inv (Or.inl rfl) n0 gs acc w hmono hrb hacc hw
    obtain ⟨hm1, hrb1, hlt1, ⟨ext1, hext1⟩, heval1⟩ := hstep
    have hlen_le : gs.length ≤ (appendGate GateOp.and n0 gs acc w).1.length := by
      rw [hext1, List.length_append]; omega
    have hws' : ∀ w' ∈ ws, w' < n0 + (appendGate GateOp.and n0 gs acc w).1.length := by
      intro w' hw'
      exact lt_of_lt_of_le (hws w' (List.mem_cons_of_mem w hw')) (by omega)
    obtain ⟨hm2, hrb2, hlt2, ⟨ext2, hext2⟩, heval2⟩ := ih _ _ hm1 hrb1 hlt1 hws'
    refine ⟨hm2, hrb2, hlt2, ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩, ?_⟩
    intro x hx
    rw [heval2 x hx, heval1 x hx]
    have hpref : ∀ u < n0 + gs.length,
        (Circuit.wires ⟨(appendGate GateOp.and n0 gs acc w).1, 0⟩ x).getD u false =
        (Circuit.wires ⟨gs, 0⟩ x).getD u false := by
      intro u hu
      simp only [Circuit.wires, hext1]
      exact foldl_wires_prefix gs ext1 x u (by omega)
    have hall : ws.all (fun u => (Circuit.wires ⟨(appendGate GateOp.and n0 gs acc w).1, 0⟩ x).getD u false) =
        ws.all (fun u => (Circuit.wires ⟨gs, 0⟩ x).getD u false) :=
      list_all_congr (fun u hu => hpref u (hws u (List.mem_cons_of_mem w hu)))
    rw [hall]
    simp [GateOp.eval, Bool.and_assoc]

private def buildDnf (n0 : Nat) : List Gate → Nat → List (List Nat) → Nat → List Gate × Nat
  | gs, acc, [], _ => (gs, acc)
  | gs, acc, term :: rest, wTrue =>
    let p1 := chainAnd n0 gs wTrue term
    let p2 := appendGate GateOp.or n0 p1.1 acc p1.2
    buildDnf n0 p2.1 p2.2 rest wTrue

private lemma buildDnf_inv (n0 : Nat) (terms : List (List Nat)) (gs : List Gate) (acc wTrue : Nat)
    (hmono : Monotone2 ⟨gs, 0⟩) (hrb : ReadsBack n0 ⟨gs, 0⟩)
    (hacc : acc < n0 + gs.length) (hTrue : wTrue < n0 + gs.length)
    (hterms : ∀ term ∈ terms, ∀ w ∈ term, w < n0 + gs.length) :
    let p := buildDnf n0 gs acc terms wTrue
    Monotone2 ⟨p.1, 0⟩ ∧ ReadsBack n0 ⟨p.1, 0⟩ ∧ p.2 < n0 + p.1.length ∧
    (∃ ext, p.1 = gs ++ ext) ∧
    (∀ x : List Bool, x.length = n0 →
      (Circuit.wires ⟨gs, 0⟩ x).getD wTrue false = true →
      (Circuit.wires ⟨p.1, 0⟩ x).getD p.2 false =
      ((Circuit.wires ⟨gs, 0⟩ x).getD acc false ||
        terms.any (fun term => term.all (fun w => (Circuit.wires ⟨gs, 0⟩ x).getD w false)))) := by
  dsimp only
  induction terms generalizing gs acc with
  | nil =>
    dsimp only [buildDnf]
    refine ⟨hmono, hrb, hacc, ⟨[], by simp⟩, fun x _ _ => by simp⟩
  | cons term rest ih =>
    dsimp only [buildDnf]
    have hterm := hterms term List.mem_cons_self
    obtain ⟨hm1, hrb1, hlt1, ⟨ext1, hext1⟩, heval1⟩ :=
      chainAnd_inv n0 term gs wTrue hmono hrb hTrue hterm
    have hlen1 : gs.length ≤ (chainAnd n0 gs wTrue term).1.length := by
      rw [hext1, List.length_append]; omega
    have hacc1 : acc < n0 + (chainAnd n0 gs wTrue term).1.length := by omega
    obtain ⟨hm2, hrb2, hlt2, ⟨ext2, hext2⟩, heval2⟩ :=
      appendGate_inv (Or.inr rfl) n0 _ acc _ hm1 hrb1 hacc1 hlt1
    have hlen2 : gs.length ≤ (appendGate GateOp.or n0 (chainAnd n0 gs wTrue term).1 acc
        (chainAnd n0 gs wTrue term).2).1.length := by
      rw [hext2, hext1, List.length_append, List.length_append]; omega
    have hTrue2 : wTrue < n0 + (appendGate GateOp.or n0 (chainAnd n0 gs wTrue term).1 acc
        (chainAnd n0 gs wTrue term).2).1.length := by omega
    have hrest : ∀ t ∈ rest, ∀ w ∈ t, w < n0 + (appendGate GateOp.or n0 (chainAnd n0 gs wTrue term).1 acc
        (chainAnd n0 gs wTrue term).2).1.length := by
      intro t ht w hw
      exact lt_of_lt_of_le (hterms t (List.mem_cons_of_mem term ht) w hw) (by omega)
    obtain ⟨hm3, hrb3, hlt3, ⟨ext3, hext3⟩, heval3⟩ := ih _ _ hm2 hrb2 hlt2 hTrue2 hrest
    refine ⟨hm3, hrb3, hlt3,
      ⟨ext1 ++ ext2 ++ ext3, by rw [hext3, hext2, hext1]; simp [List.append_assoc]⟩, ?_⟩
    intro x hx hwt
    have hpref1 : ∀ u < n0 + gs.length,
        (Circuit.wires ⟨(chainAnd n0 gs wTrue term).1, 0⟩ x).getD u false =
        (Circuit.wires ⟨gs, 0⟩ x).getD u false := by
      intro u hu
      simp only [Circuit.wires, hext1]
      exact foldl_wires_prefix gs ext1 x u (by omega)
    have hpref2 : ∀ u < n0 + gs.length,
        (Circuit.wires ⟨(appendGate GateOp.or n0 (chainAnd n0 gs wTrue term).1 acc
          (chainAnd n0 gs wTrue term).2).1, 0⟩ x).getD u false =
        (Circuit.wires ⟨gs, 0⟩ x).getD u false := by
      intro u hu
      simp only [Circuit.wires]
      rw [hext2, hext1, List.append_assoc]
      exact foldl_wires_prefix gs (ext1 ++ ext2) x u (by omega)
    rw [heval3 x hx (by rw [hpref2 wTrue hTrue]; exact hwt), heval2 x hx, hpref1 acc hacc,
      heval1 x hx, hwt]
    have hany : rest.any (fun t => t.all (fun w =>
          (Circuit.wires ⟨(appendGate GateOp.or n0 (chainAnd n0 gs wTrue term).1 acc
            (chainAnd n0 gs wTrue term).2).1, 0⟩ x).getD w false)) =
        rest.any (fun t => t.all (fun w => (Circuit.wires ⟨gs, 0⟩ x).getD w false)) :=
      list_any_congr (fun t ht => list_all_congr (fun w hw =>
        hpref2 w (hterms t (List.mem_cons_of_mem term ht) w hw)))
    rw [hany]
    simp [GateOp.eval, Bool.or_assoc]

private lemma keeps_iff_overlap :
    ∀ n m : Nat, 3 ≤ n →
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let D := 2 ^ (n - 1) - n
    let W := Finset (Fin n)
    ∀ row : Fin m → W,
      (∀ (lost : Finset (Fin m)), lost.card < D → ∀ (S : Finset (Fin n)) (p : Nat),
        let bit := fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x)
        let neg := fun (i : Fin n) (x : Finset (Fin n)) => !(bit i x)
        let raw : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
        let L := (raw ∪ S.image neg).toList
        (∃ C : Circuit,
          Monotone2 C ∧ ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length + C.size,
            ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
          S = Finset.univ) ↔
      ∀ i : Fin n, D ≤ ovC (mult row) i := by
  intro n m hn
  let : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  dsimp only
  intro row
  constructor
  · intro hkeeps i
    by_contra hlt
    push Not at hlt
    let fib : Finset (Fin n) → Finset (Fin m) := fun A => Finset.univ.filter (fun k : Fin m => row k = A)
    let pickLost : Finset (Fin n) → Finset (Fin m) := fun A =>
      if (fib A).card ≤ (fib (insert i A)).card then fib A else fib (insert i A)
    let S0 := Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A)
    let lost : Finset (Fin m) := S0.biUnion pickLost
    have hdisj : ∀ A1 ∈ S0, ∀ A2 ∈ S0, A1 ≠ A2 → Disjoint (pickLost A1) (pickLost A2) := by
      intro A1 hA1 A2 hA2 hne
      rw [disjoint_left]
      intro k hk1 hk2
      have hi1 : i ∉ A1 := (mem_filter.mp hA1).2
      have hi2 : i ∉ A2 := (mem_filter.mp hA2).2
      have h1 : row k = A1 ∨ row k = insert i A1 := by
        unfold pickLost at hk1; split_ifs at hk1 <;> [left; right] <;> exact (mem_filter.mp hk1).2
      have h2 : row k = A2 ∨ row k = insert i A2 := by
        unfold pickLost at hk2; split_ifs at hk2 <;> [left; right] <;> exact (mem_filter.mp hk2).2
      have heq : A1 = A2 := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact h1.symm.trans h2
        · exfalso; have : i ∈ A1 := by rw [← h1, h2]; exact mem_insert_self i A2
          exact hi1 this
        · exfalso; have : i ∈ A2 := by rw [← h2, h1]; exact mem_insert_self i A1
          exact hi2 this
        · have := congrArg (fun X => X.erase i) (h1.symm.trans h2)
          simpa [erase_insert hi1, erase_insert hi2] using this
      exact hne heq
    have hfib_eq : ∀ A : Finset (Fin n), (fib A).card = mult row A := fun A =>
      congrArg Finset.card (by ext k; simp [fib])
    have hlost_card : lost.card = ovC (mult row) i := by
      unfold lost ovC
      rw [card_biUnion (fun A1 h1 A2 h2 hne => hdisj A1 h1 A2 h2 hne)]
      apply sum_congr (by ext A; simp [S0])
      intro A _
      unfold pickLost
      split_ifs with h
      · have h' : mult row A ≤ mult row (insert i A) := by
          rw [← hfib_eq A, ← hfib_eq (insert i A)]; exact h
        rw [hfib_eq A]
        exact (min_eq_left h').symm.trans
          (congrArg (fun X => min (mult row A) (mult row X)) (by ext x; simp))
      · have h' : mult row (insert i A) ≤ mult row A := le_of_not_ge (by
          rw [← hfib_eq A, ← hfib_eq (insert i A)]; exact h)
        rw [hfib_eq (insert i A)]
        exact (min_eq_right h').symm.trans
          (congrArg (fun X => min (mult row A) (mult row X)) (by ext x; simp))
    have hlost_lt : lost.card < 2 ^ (n - 1) - n := by rw [hlost_card]; exact hlt
    have hno_pair : ∀ A : Finset (Fin n), i ∉ A →
        ¬ ((∃ k0 : Fin m, k0 ∉ lost ∧ row k0 = A) ∧ (∃ k1 : Fin m, k1 ∉ lost ∧ row k1 = insert i A)) := by
      rintro A hiA ⟨⟨k0, hk0, hr0⟩, ⟨k1, hk1, hr1⟩⟩
      have hA : A ∈ S0 := mem_filter.mpr ⟨mem_univ A, hiA⟩
      by_cases hle : (fib A).card ≤ (fib (insert i A)).card
      · apply hk0
        exact mem_biUnion.mpr ⟨A, hA, by simp [pickLost, hle, fib, hr0]⟩
      · apply hk1
        exact mem_biUnion.mpr ⟨A, hA, by simp [pickLost, hle, fib, hr1]⟩
    let S : Finset (Fin n) := Finset.univ.erase i
    let bit := fun (j : Fin n) (x : Finset (Fin n)) => decide (j ∈ x)
    let neg := fun (j : Fin n) (x : Finset (Fin n)) => !(bit j x)
    let raw : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
    let L := (raw ∪ S.image neg).toList
    have hmem_idx : ∀ g : Finset (Fin n) → Bool, g ∈ raw ∪ S.image neg →
        ∃ w < L.length, ∀ x : Finset (Fin n), (L.map (fun h => h x)).getD w false = g x := by
      intro g hg
      have hgL : g ∈ L := Finset.mem_toList.mpr hg
      obtain ⟨w, hw, hgw⟩ := List.getElem_of_mem hgL
      refine ⟨w, hw, fun x => ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hw,
        Option.map_some, Option.getD_some, hgw]
    obtain ⟨wFalse, hwFalse_lt, hwFalse⟩ := hmem_idx (fun _ => false) (by simp [raw])
    obtain ⟨wTrue, hwTrue_lt, hwTrue⟩ := hmem_idx (fun _ => true) (by simp [raw])
    have hex_pos : ∀ j : Fin n, ∃ w < L.length, ∀ x, (L.map (fun h => h x)).getD w false = bit j x :=
      fun j => hmem_idx (bit j) (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j))))
    choose wPos hwPos_lt hwPos using hex_pos
    have hex_neg : ∀ j : Fin n, j ≠ i → ∃ w < L.length, ∀ x, (L.map (fun h => h x)).getD w false = neg j x :=
      fun j hji => hmem_idx (neg j) (mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨hji, mem_univ j⟩)))
    let wNeg : Fin n → Nat := fun j => if h : j ≠ i then Classical.choose (hex_neg j h) else wFalse
    have hwNeg_lt : ∀ j : Fin n, j ≠ i → wNeg j < L.length := fun j h => by
      dsimp only [wNeg]; split_ifs; exact (Classical.choose_spec (hex_neg j h)).1
    have hwNeg : ∀ j : Fin n, j ≠ i → ∀ x, (L.map (fun h => h x)).getD (wNeg j) false = neg j x := fun j h => by
      dsimp only [wNeg]; split_ifs; exact (Classical.choose_spec (hex_neg j h)).2
    let keep0 : Finset (Finset (Fin n)) :=
      S0.filter (fun A => ∃ k : Fin m, k ∉ lost ∧ row k = A)
    let others : List (Fin n) := (Finset.univ.erase i).toList
    let mkTerm : Finset (Fin n) → List Nat := fun A =>
      others.map (fun j => if j ∈ A then wPos j else wNeg j)
    let terms : List (List Nat) := keep0.toList.map mkTerm
    have hterms_lt : ∀ t ∈ terms, ∀ w ∈ t, w < L.length + ([] : List Gate).length := by
      intro t ht w hw
      simp only [terms, List.mem_map] at ht
      obtain ⟨A, _, rfl⟩ := ht
      simp only [mkTerm, List.mem_map] at hw
      obtain ⟨j, hj, rfl⟩ := hw
      have hji : j ≠ i := (mem_erase.mp (Finset.mem_toList.mp hj)).1
      simp only [List.length_nil, Nat.add_zero]
      split_ifs
      · exact hwPos_lt j
      · exact hwNeg_lt j hji
    have hd := buildDnf_inv L.length terms [] wFalse wTrue
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun j hj => by simp at hj)
      (by simpa using hwFalse_lt)
      (by simpa using hwTrue_lt)
      hterms_lt
    obtain ⟨hmono, hrb, hout_lt, _, heval⟩ := hd
    let p := buildDnf L.length [] wFalse terms wTrue
    let C : Circuit := ⟨p.1, p.2⟩
    have hS_univ : S = Finset.univ := (hkeeps lost hlost_lt S C.size).mp (by
      refine ⟨C, hmono, hrb, hout_lt, le_rfl, ?_⟩
      intro j
      by_cases hji : j = i
      · subst hji
        refine ⟨C.output, hout_lt, ?_⟩
        intro k hk
        have hxlen : (L.map (fun g => g (row k))).length = L.length := List.length_map _
        have hwt : (Circuit.wires ⟨[], 0⟩ (L.map (fun g => g (row k)))).getD wTrue false = true := by
          simpa [Circuit.wires] using hwTrue (row k)
        have hwf : (Circuit.wires ⟨[], 0⟩ (L.map (fun g => g (row k)))).getD wFalse false = false := by
          simpa [Circuit.wires] using hwFalse (row k)
        change (Circuit.wires ⟨p.1, 0⟩ (L.map (fun g => g (row k)))).getD p.2 false = _
        rw [heval _ hxlen hwt, hwf, Bool.false_or]
        have hterm_eval : ∀ A : Finset (Fin n),
            (mkTerm A).all (fun w => (Circuit.wires ⟨[], 0⟩ (L.map (fun g => g (row k)))).getD w false) = true ↔
            ∀ t : Fin n, t ≠ j → (t ∈ row k ↔ t ∈ A) := by
          intro A
          simp only [mkTerm, List.all_map, List.all_eq_true, Function.comp_apply, Circuit.wires,
            List.foldl_nil]
          constructor
          · intro hall t ht
            have htO : t ∈ others := Finset.mem_toList.mpr (mem_erase.mpr ⟨ht, mem_univ t⟩)
            have h1 := hall t htO
            by_cases htA : t ∈ A
            · simp only [htA, ↓reduceIte, hwPos t (row k), bit, decide_eq_true_eq] at h1
              simp [h1, htA]
            · simp only [htA, ↓reduceIte, hwNeg t ht (row k), neg, bit, Bool.not_eq_true',
                decide_eq_false_iff_not] at h1
              simp [h1, htA]
          · intro hall t htO
            have ht : t ≠ j := (mem_erase.mp (Finset.mem_toList.mp htO)).1
            by_cases htA : t ∈ A
            · simp only [htA, ↓reduceIte, hwPos t (row k), bit, decide_eq_true_eq]
              exact (hall t ht).mpr htA
            · simp only [htA, ↓reduceIte, hwNeg t ht (row k), neg, bit, Bool.not_eq_true',
                decide_eq_false_iff_not]
              exact fun h => htA ((hall t ht).mp h)
        by_cases hjrk : j ∈ row k
        · have hneg : (!decide (j ∈ row k)) = false := by simp [hjrk]
          rw [hneg, Bool.eq_false_iff]
          intro hany
          rw [List.any_eq_true] at hany
          obtain ⟨tm, htm, htm_true⟩ := hany
          simp only [terms, List.mem_map] at htm
          obtain ⟨A, hA, rfl⟩ := htm
          have hA' := mem_filter.mp (Finset.mem_toList.mp hA)
          have hjA : j ∉ A := (mem_filter.mp hA'.1).2
          have hall := (hterm_eval A).mp htm_true
          have heq : row k = insert j A := by
            ext t
            rw [mem_insert]
            by_cases htj : t = j
            · subst htj; simp [hjrk]
            · simp [htj, hall t htj]
          exact hno_pair A hjA ⟨hA'.2, ⟨k, hk, heq⟩⟩
        · have hneg : (!decide (j ∈ row k)) = true := by simp [hjrk]
          rw [hneg, List.any_eq_true]
          refine ⟨mkTerm (row k), ?_, (hterm_eval (row k)).mpr (fun _ _ => Iff.rfl)⟩
          simp only [terms, List.mem_map]
          exact ⟨row k, Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hjrk⟩, k, hk, rfl⟩), rfl⟩
      · refine ⟨wNeg j, Nat.lt_of_lt_of_le (hwNeg_lt j hji) (Nat.le_add_right _ _), ?_⟩
        intro k _
        have hpref : (C.wires (L.map (fun g => g (row k)))).getD (wNeg j) false =
            (L.map (fun g => g (row k))).getD (wNeg j) false := by
          have h1 := foldl_wires_prefix [] C.gates (L.map (fun g => g (row k))) (wNeg j)
            (by rw [List.length_map, List.length_nil, Nat.add_zero]; exact hwNeg_lt j hji)
          simpa [Circuit.wires] using h1
        rw [hpref]
        exact hwNeg j hji (row k))
    have : i ∈ S := by rw [hS_univ]; exact mem_univ i
    exact (mem_erase.mp this).1 rfl
  · intro hov lost hlost S p
    let bit := fun (j : Fin n) (x : Finset (Fin n)) => decide (j ∈ x)
    let neg := fun (j : Fin n) (x : Finset (Fin n)) => !(bit j x)
    let raw : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
    let L := (raw ∪ S.image neg).toList
    constructor
    · rintro ⟨C, hmono, _, _, _, hcomp⟩
      by_contra hne
      have hnot_sub : ¬ Finset.univ ⊆ S := fun hsub => hne (Subset.antisymm (subset_univ S) hsub)
      obtain ⟨i, _, hiS⟩ := not_subset.mp hnot_sub
      let S0 := Finset.univ.filter (fun A : Finset (Fin n) => i ∉ A)
      have hex_pair : ∃ A ∈ S0, (∃ k0 : Fin m, k0 ∉ lost ∧ row k0 = A) ∧
          (∃ k1 : Fin m, k1 ∉ lost ∧ row k1 = insert i A) := by
        by_contra hnone
        push Not at hnone
        let fibL : Finset (Fin n) → Finset (Fin m) := fun A => lost.filter (fun k => row k = A)
        have hbound : ∀ A ∈ S0, min (mult row A) (mult row (insert i A)) ≤
            (fibL A).card + (fibL (insert i A)).card := by
          intro A hA
          by_cases h0 : ∃ k0 : Fin m, k0 ∉ lost ∧ row k0 = A
          · have h1 := hnone A hA h0
            have hle : mult row (insert i A) ≤ (fibL (insert i A)).card := by
              unfold mult
              apply card_le_card
              intro k hk
              simp only [mem_filter] at hk
              have hrk := hk.2
              by_contra hnl
              exact h1 k (fun h => hnl (mem_filter.mpr ⟨h, hrk⟩)) hrk
            exact le_trans (min_le_right _ _) (le_trans hle (Nat.le_add_left _ _))
          · push Not at h0
            have hle : mult row A ≤ (fibL A).card := by
              unfold mult
              apply card_le_card
              intro k hk
              simp only [mem_filter] at hk
              have hrk := hk.2
              by_contra hnl
              exact h0 k (fun h => hnl (mem_filter.mpr ⟨h, hrk⟩)) hrk
            exact le_trans (min_le_left _ _) (le_trans hle (Nat.le_add_right _ _))
        have hov_eq : ovC (mult row) i = ∑ A ∈ S0, min (mult row A) (mult row (insert i A)) := by
          unfold ovC
          exact sum_congr (by ext A; simp [S0])
            (fun A _ => congrArg (fun X => min (mult row A) (mult row X)) (by ext x; simp))
        have hsum_le : ovC (mult row) i ≤ ∑ A ∈ S0, ((fibL A).card + (fibL (insert i A)).card) := by
          rw [hov_eq]
          exact sum_le_sum hbound
        have htot_lost : ∑ A ∈ S0, ((fibL A).card + (fibL (insert i A)).card) = lost.card := by
          have hsplit := sum_split_axis i (fun A => (fibL A).card)
          have hS0_sum : ∑ A ∈ S0, ((fibL A).card + (fibL (insert i A)).card) =
              ∑ A : Finset (Fin n), (fibL A).card := by
            rw [hsplit]
            exact sum_congr (by ext A; simp [S0])
              (fun A _ => congrArg (fun X => (fibL A).card + (fibL X).card) (by ext x; simp))
          have hfibw := (Finset.card_eq_sum_card_fiberwise (f := row) (s := lost)
            (t := Finset.univ) (fun _ _ => mem_univ _)).symm
          rw [hS0_sum, ← hfibw]
        exact Nat.not_le_of_lt hlost (le_trans (hov i) (le_trans hsum_le (le_of_eq htot_lost)))
      obtain ⟨A, hA, ⟨k0, hk0, hr0⟩, ⟨k1, hk1, hr1⟩⟩ := hex_pair
      have hiA : i ∉ A := (mem_filter.mp hA).2
      obtain ⟨j, _, hj⟩ := hcomp i
      have hinp_mono : ∀ idx, (L.map (fun g => g (row k0))).getD idx false ≤
          (L.map (fun g => g (row k1))).getD idx false := by
        intro idx
        by_cases hidx : idx < L.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx,
            Option.map_some, Option.getD_some, hr0, hr1]
          have hgmem : L[idx] ∈ raw ∪ S.image neg := Finset.mem_toList.mp (List.getElem_mem hidx)
          simp only [raw, mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at hgmem
          rcases hgmem with ((h | h) | ⟨t, h⟩) | ⟨t, htS, h⟩
          · rw [h]
          · rw [h]
          · rw [← h]
            by_cases hti : t = i
            · subst hti; simp [bit, hiA]
            · simp [bit, hti]
          · rw [← h]
            have hti : t ≠ i := fun heq => hiS (heq ▸ htS)
            simp [neg, bit, hti]
        · have hge : L.length ≤ idx := Nat.le_of_not_lt hidx
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_none hge, Option.map_none, Option.getD_none, le_rfl]
      have hwle := wires_mono C hmono _ _ hinp_mono (by simp) j
      rw [hj k0 hk0, hj k1 hk1, hr0, hr1] at hwle
      have h0t : (!decide (i ∈ A)) = true := by simp [hiA]
      have h1f : (!decide (i ∈ insert i A)) = false := by simp
      rw [h0t, h1f] at hwle
      exact Bool.noConfusion (hwle rfl)
    · intro hSuniv
      have hLpos : 0 < L.length := by
        have hmem : (fun _ : Finset (Fin n) => false) ∈ L :=
          Finset.mem_toList.mpr (mem_union_left _ (mem_union_left _ (mem_insert_self _ _)))
        exact List.length_pos_of_mem hmem
      refine ⟨⟨[], 0⟩, fun _ h => False.elim (List.not_mem_nil h),
        fun j hj => by simp at hj,
        by change 0 < L.length + 0; rw [Nat.add_zero]; exact hLpos, Nat.zero_le p, ?_⟩
      intro i
      have hmem : neg i ∈ L := by
        rw [Finset.mem_toList, hSuniv]
        exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
      obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmem
      refine ⟨j, by change j < L.length + 0; rw [Nat.add_zero]; exact hj, fun k _ => ?_⟩
      change (L.map (fun g => g (row k))).getD j false = neg i (row k)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, hgj]

end Circuits

section MainProof

private lemma overlap_iff_tree {n : Nat} (hn : 3 ≤ n) (row : Fin (2 ^ n - (n + 1)) → Finset (Fin n)) :
    (∀ i : Fin n, 2 ^ (n - 1) - n ≤ ovC (mult row) i) ↔
      Function.Injective row ∧ ∃ (hole : Fin (n + 1) → Finset (Fin n)) (axis : Equiv.Perm (Fin n)),
        Function.Injective hole ∧
        (∀ A : Finset (Fin n), (∃ k, row k = A) ↔ ¬ ∃ j, hole j = A) ∧
        ∀ i : Fin n, ∃ j : Fin (n + 1), j.val < i.succ.val ∧
          hole i.succ = flip (axis i) (hole j) := by
  have hDpos : 1 ≤ 2 ^ (n - 1) - n := by have := two_pow_pred_gt hn; omega
  have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ]
    ring
  constructor
  · intro hov
    have hinj : Function.Injective row := injective_of_overlap hn row hov
    let H : Finset (Finset (Fin n)) := Finset.univ \ Finset.univ.image row
    have hHcard : H.card = n + 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_finset, Fintype.card_fin,
        card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      omega
    have hmult_eq : mult row = fun A => if A ∈ H then 0 else 1 := by
      funext A
      by_cases hA : A ∈ H
      · simp only [hA, ↓reduceIte, mult, card_eq_zero, filter_eq_empty_iff]
        intro k _ hrk
        exact (mem_sdiff.mp hA).2 (mem_image.mpr ⟨k, mem_univ k, hrk⟩)
      · simp only [hA, ↓reduceIte]
        have hmem : A ∈ Finset.univ.image row := by
          simp only [H, mem_sdiff, mem_univ, true_and, not_not] at hA
          exact hA
        obtain ⟨k0, _, rfl⟩ := mem_image.mp hmem
        have hfilt : Finset.univ.filter (fun k => row k = row k0) = {k0} := by
          ext k
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
        unfold mult
        rw [hfilt, card_singleton]
    have hedg : ∀ r : Fin n, ∃ A : Finset (Fin n), r ∉ A ∧ A ∈ H ∧ insert r A ∈ H := by
      intro r
      have hid := ovC_indicator_identity H r
      rw [← hmult_eq, hHcard] at hid
      have hr := hov r
      have hpos : 0 < (Finset.univ.filter (fun A : Finset (Fin n) => r ∉ A ∧ A ∈ H ∧ insert r A ∈ H)).card := by
        omega
      obtain ⟨A, hA⟩ := Finset.card_pos.mp hpos
      exact ⟨A, (mem_filter.mp hA).2⟩
    choose a ha_not haH hbaH using hedg
    let b : Fin n → Finset (Fin n) := fun r => insert r (a r)
    obtain ⟨hole, axis, hhole_inj, hhole_img, hstep⟩ :=
      exists_tree_ordering H hHcard a b haH hbaH (fun r => ⟨ha_not r, rfl⟩)
    refine ⟨hinj, hole, axis, hhole_inj, ?_, hstep⟩
    intro A
    rw [hhole_img A]
    simp only [H, mem_sdiff, mem_univ, true_and, not_not, mem_image]
  · rintro ⟨hinj, hole, axis, hhole_inj, hpart, hstep⟩
    let H := Finset.univ.image hole
    have hHcard : H.card = n + 1 := by
      rw [card_image_of_injective _ hhole_inj, card_univ, Fintype.card_fin]
    have hmult_eq : mult row = fun A => if A ∈ H then 0 else 1 := by
      funext A
      by_cases hA : A ∈ H
      · simp only [hA, ↓reduceIte, mult, card_eq_zero, filter_eq_empty_iff]
        intro k _ hrk
        obtain ⟨j, _, rfl⟩ := mem_image.mp hA
        exact ((hpart (hole j)).mp ⟨k, hrk⟩) ⟨j, rfl⟩
      · simp only [hA, ↓reduceIte]
        have hnotj : ¬ ∃ j, hole j = A := fun ⟨j, hj⟩ => hA (mem_image.mpr ⟨j, mem_univ j, hj⟩)
        obtain ⟨k0, rfl⟩ := (hpart A).mpr hnotj
        have hfilt : Finset.univ.filter (fun k => row k = row k0) = {k0} := by
          ext k
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
        unfold mult
        rw [hfilt, card_singleton]
    intro r
    have hid := ovC_indicator_identity H r
    rw [← hmult_eq, hHcard] at hid
    let i := axis.symm r
    obtain ⟨j, _, hjeq⟩ := hstep i
    have hax : axis i = r := axis.apply_symm_apply r
    rw [hax] at hjeq
    have hpos : 1 ≤ (Finset.univ.filter (fun A : Finset (Fin n) => r ∉ A ∧ A ∈ H ∧ insert r A ∈ H)).card := by
      by_cases hrj : r ∈ hole j
      · have h1 : hole i.succ = (hole j).erase r := by simpa [flip, hrj] using hjeq
        refine Finset.one_le_card.mpr ⟨hole i.succ, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩⟩
        · rw [h1]; exact notMem_erase r _
        · exact mem_image_of_mem _ (mem_univ _)
        · rw [h1, insert_erase hrj]; exact mem_image_of_mem _ (mem_univ _)
      · have h1 : hole i.succ = insert r (hole j) := by simpa [flip, hrj] using hjeq
        refine Finset.one_le_card.mpr ⟨hole j, mem_filter.mpr ⟨mem_univ _, hrj, ?_, ?_⟩⟩
        · exact mem_image_of_mem _ (mem_univ _)
        · rw [← h1]; exact mem_image_of_mem _ (mem_univ _)
    omega

private lemma exists_star_bank {n : Nat} (hn : 3 ≤ n) :
    ∃ row : Fin (2 ^ n - (n + 1)) → Finset (Fin n),
      ∀ i : Fin n, 2 ^ (n - 1) - n ≤ ovC (mult row) i := by
  have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ]
    ring
  have hDpos : 1 ≤ 2 ^ (n - 1) - n := by have := two_pow_pred_gt hn; omega
  let hole : Fin (n + 1) → Finset (Fin n) := fun j =>
    Fin.cases ∅ (fun i => {i}) j
  have hhole_inj : Function.Injective hole := by
    intro x y
    refine Fin.cases ?_ ?_ x <;> refine Fin.cases ?_ ?_ y
    · intro _; rfl
    · intro i h
      simp only [hole, Fin.cases_zero, Fin.cases_succ] at h
      exact False.elim (singleton_ne_empty i h.symm)
    · intro i h
      simp only [hole, Fin.cases_zero, Fin.cases_succ] at h
      exact False.elim (singleton_ne_empty i h)
    · intro i j h
      simp only [hole, Fin.cases_succ] at h
      exact congrArg Fin.succ (singleton_injective h)
  let H := Finset.univ.image hole
  have hHcard : H.card = n + 1 := by
    rw [card_image_of_injective _ hhole_inj, card_univ, Fintype.card_fin]
  let rem := (Finset.univ : Finset (Finset (Fin n))) \ H
  have hrem_card : rem.card = 2 ^ n - (n + 1) := by
    rw [card_sdiff_of_subset (subset_univ H), card_univ, Fintype.card_finset, Fintype.card_fin, hHcard]
  let e : {A : Finset (Fin n) // A ∈ rem} ≃ Fin (2 ^ n - (n + 1)) :=
    Fintype.equivFinOfCardEq (by simp [hrem_card])
  let row : Fin (2 ^ n - (n + 1)) → Finset (Fin n) := fun k => (e.symm k).val
  have hrow_inj : Function.Injective row := by
    intro k1 k2 h
    have : e.symm k1 = e.symm k2 := Subtype.ext h
    exact e.symm.injective this
  refine ⟨row, (overlap_iff_tree hn row).mpr ⟨hrow_inj, hole, Equiv.refl (Fin n), hhole_inj, ?_, ?_⟩⟩
  · intro A
    constructor
    · rintro ⟨k, rfl⟩ ⟨j, hj⟩
      have hmem : row k ∈ rem := (e.symm k).property
      exact (mem_sdiff.mp hmem).2 (mem_image.mpr ⟨j, mem_univ j, hj⟩)
    · intro hnot
      have hArem : A ∈ rem := mem_sdiff.mpr ⟨mem_univ A, fun hH => by
        obtain ⟨j, _, hj⟩ := mem_image.mp hH
        exact hnot ⟨j, hj⟩⟩
      exact ⟨e ⟨A, hArem⟩, by simp [row]⟩
  · intro i
    refine ⟨0, by simp, ?_⟩
    simp [hole, flip]

private lemma min_size_of_overlap {n m : Nat} (hn : 3 ≤ n) (row : Fin m → Finset (Fin n))
    (hov : ∀ i : Fin n, 2 ^ (n - 1) - n ≤ ovC (mult row) i) :
    2 ^ n - (n + 1) ≤ m := by
  by_contra hlt
  push Not at hlt
  have hDpos : 1 ≤ 2 ^ (n - 1) - n := by have := two_pow_pred_gt hn; omega
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    have hov0 : ovC (mult row) ⟨0, by omega⟩ = 0 := by
      unfold ovC mult
      apply sum_eq_zero
      intro A _
      simp
    have := hov ⟨0, by omega⟩
    omega
  let M := 2 ^ n - (n + 1)
  let row' : Fin M → Finset (Fin n) := fun k =>
    if h : k.val < m then row ⟨k.val, h⟩ else row ⟨0, hm_pos⟩
  have hmult_le : ∀ A, mult row A ≤ mult row' A := by
    intro A
    unfold mult
    let f : Fin m → Fin M := fun k => ⟨k.val, lt_trans k.isLt hlt⟩
    have hf_inj : Function.Injective f := fun a b h => Fin.ext (congrArg (Fin.val : Fin M → Nat) h)
    have hsub : (Finset.univ.filter (fun k : Fin m => row k = A)).image f ⊆
        Finset.univ.filter (fun k : Fin M => row' k = A) := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      have hrj := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _, by simp [row', f, j.isLt, hrj]⟩
    calc (Finset.univ.filter (fun k : Fin m => row k = A)).card
        = ((Finset.univ.filter (fun k : Fin m => row k = A)).image f).card :=
          (card_image_of_injective _ hf_inj).symm
      _ ≤ (Finset.univ.filter (fun k : Fin M => row' k = A)).card := card_le_card hsub
  have hov' : ∀ i : Fin n, 2 ^ (n - 1) - n ≤ ovC (mult row') i := by
    intro i
    refine le_trans (hov i) ?_
    unfold ovC
    apply sum_le_sum
    intro A _
    exact le_min (le_trans (min_le_left _ _) (hmult_le A))
      (le_trans (min_le_right _ _) (hmult_le (insert i A)))
  have hinj' : Function.Injective row' := injective_of_overlap hn row' hov'
  have heq : row' ⟨0, by omega⟩ = row' ⟨m, hlt⟩ := by
    simp [row', hm_pos]
  have h0m := hinj' heq
  have := congrArg Fin.val h0m
  dsimp at this
  omega

end MainProof

end PEqualNP.Outside.L_lib_1568

theorem PEqualNP.Outside.L_lib_1568 : (∀ n : Nat, 3 ≤ n →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let D := 2^(n-1)-n
  let M := 2^n-(n+1)
  let W := Finset (Fin n)
  let keeps := fun (s m : Nat) (row : Fin m → Finset (Fin s)) =>
    ∀ (lost : Finset (Fin m)), lost.card < D → ∀ (S : Finset (Fin s)) (p : Nat),
      let bit := fun (i : Fin s) (x : Finset (Fin s)) => decide (i ∈ x)
      let neg := fun (i : Fin s) (x : Finset (Fin s)) => !(bit i x)
      let raw : Finset (Finset (Fin s) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin s, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ
  (∀ b : Nat, (∃ m ≤ b, ∃ row : Fin m → W, keeps n m row) ↔ M ≤ b) ∧
  ∀ row : Fin M → W, keeps n M row ↔
    Function.Injective row ∧ ∃ (hole : Fin (n+1) → W) (axis : Equiv.Perm (Fin n)),
      Function.Injective hole ∧
      (∀ A : W, (∃ k, row k = A) ↔ ¬ ∃ j, hole j = A) ∧
      ∀ i : Fin n, ∃ j : Fin (n+1), j.val < i.succ.val ∧
        hole i.succ = if axis i ∈ hole j then (hole j).erase (axis i)
                      else insert (axis i) (hole j)) := by
  intro n hn
  let : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  dsimp only
  constructor
  · intro b
    constructor
    · rintro ⟨m, hmb, row, hkeeps⟩
      have hov := (PEqualNP.Outside.L_lib_1568.keeps_iff_overlap n m hn row).mp hkeeps
      exact le_trans (PEqualNP.Outside.L_lib_1568.min_size_of_overlap hn row hov) hmb
    · intro hMb
      obtain ⟨row, hov⟩ := PEqualNP.Outside.L_lib_1568.exists_star_bank hn
      exact ⟨2 ^ n - (n + 1), hMb, row,
        (PEqualNP.Outside.L_lib_1568.keeps_iff_overlap n (2 ^ n - (n + 1)) hn row).mpr hov⟩
  · intro row
    rw [PEqualNP.Outside.L_lib_1568.keeps_iff_overlap n (2 ^ n - (n + 1)) hn row]
    have hflip_eq : ∀ (r : Fin n) (A : Finset (Fin n)),
        (if r ∈ A then A.erase r else insert r A) = PEqualNP.Outside.L_lib_1568.flip r A := by
      intro r A
      unfold PEqualNP.Outside.L_lib_1568.flip
      by_cases h : r ∈ A <;> simp [h] <;> ext x <;> simp
    simp_rw [hflip_eq]
    exact PEqualNP.Outside.L_lib_1568.overlap_iff_tree hn row
