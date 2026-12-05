import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_309 :
    ∀ (n : Nat) (weight : Fin n → ℚ) (yes no : Fin n → Bool),
      (∀ i, 0 ≤ weight i) →
      let value := fun (b : Bool) => if b = true then (1 : ℚ) else 0
      |Finset.univ.sum (fun i => weight i * value (yes i)) -
        Finset.univ.sum (fun i => weight i * value (no i))| ≤
        Finset.univ.sum (fun i => if yes i ≠ no i then weight i else 0) := by
  intro n weight yes no hw value
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hwi := hw i
  cases hy : yes i <;> cases hn : no i <;> simp [value, abs_of_nonneg hwi]
