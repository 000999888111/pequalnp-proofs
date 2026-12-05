import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_310 : (
  ∀ (n m s : Nat) (weight : Fin s → ℚ) (yes no : Fin s → Fin n → Bool)
      (test : (Fin n → Bool) → Bool),
    let rank := fun (x : Fin n → Bool) => (Finset.univ.filter (fun i => x i = true)).card
    let bit := fun (b : Bool) => if b = true then (1 : ℚ) else 0
    let extend := fun (x : Fin n → Bool) => if rank x = m then test x else decide (m < rank x)
    let upper := fun (f : Fin s → Fin n → Bool) =>
      Finset.univ.sum (fun j => if m < rank (f j) then weight j else 0)
    let sumTest := fun (f : Fin s → Fin n → Bool) =>
      Finset.univ.sum (fun j => weight j * bit (extend (f j)))
    let sumSlice := fun (f : Fin s → Fin n → Bool) =>
      Finset.univ.sum (fun j => if rank (f j) = m then weight j * bit (test (f j)) else 0)
    upper yes = upper no →
      (∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) → extend x = true → extend y = true) ∧
      sumTest yes - sumTest no = sumSlice yes - sumSlice no
  ) := by
  intro n m s weight yes no test rank bit extend upper sumTest sumSlice hup
  have hsplit : ∀ f : Fin s → Fin n → Bool, sumTest f = sumSlice f + upper f := by
    intro f
    simp only [sumTest, sumSlice, upper]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [extend, bit]
    by_cases h1 : rank (f j) = m
    · simp only [h1, lt_self_iff_false, ite_true, ite_false, add_zero]
    · by_cases h2 : m < rank (f j)
      · simp only [h1, h2, ite_true, ite_false, decide_true, zero_add, mul_one]
      · simp only [h1, h2, ite_false, decide_false, zero_add, mul_zero, Bool.false_eq_true]
  refine ⟨?_, ?_⟩
  · intro x y hxy hx
    have hsub : Finset.univ.filter (fun i => x i = true) ⊆ Finset.univ.filter (fun i => y i = true) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hxy i hi
    have hle : rank x ≤ rank y := Finset.card_le_card hsub
    simp only [extend] at hx ⊢
    by_cases hxm : rank x = m
    · simp only [hxm, ite_true] at hx
      by_cases hym : rank y = m
      · have heq : Finset.univ.filter (fun i => x i = true) = Finset.univ.filter (fun i => y i = true) :=
          Finset.eq_of_subset_of_card_le hsub (by
            have e1 : rank x = (Finset.univ.filter (fun i => x i = true)).card := rfl
            have e2 : rank y = (Finset.univ.filter (fun i => y i = true)).card := rfl
            omega)
        have hxy' : x = y := by
          funext i
          have := Finset.ext_iff.mp heq i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          cases hx' : x i <;> cases hy' : y i <;> simp_all
        simp only [hym, ite_true]
        rw [← hxy']
        exact hx
      · simp only [hym, ite_false, decide_eq_true_eq]
        omega
    · simp only [hxm, ite_false, decide_eq_true_eq] at hx
      have hym : ¬ rank y = m := by omega
      simp only [hym, ite_false, decide_eq_true_eq]
      omega
  · rw [hsplit yes, hsplit no, hup]
    ring
