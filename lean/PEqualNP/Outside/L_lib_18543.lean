import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18543 : ((∀ (n : ℕ) (lam e : Fin n → ℤ) (T : ℤ),
  0 < T → (∀ i : Fin n, 0 ≤ lam i) → (∀ i : Fin n, 0 ≤ e i) →
  let E : ℤ := (Finset.univ : Finset (Fin n)).sum e;
  let R : ℤ := (Finset.univ : Finset (Fin n)).sum (fun i => lam i * e i);
  let E_in : ℤ := (Finset.univ.filter (fun i : Fin n => lam i < T)).sum e;
  let E_out : ℤ := (Finset.univ.filter (fun i : Fin n => T ≤ lam i)).sum e;
  E = E_in + E_out ∧ T * E_out ≤ R ∧ T * E - R ≤ T * E_in) ∧
(∀ g L : ℤ, 0 < g → g < L → g * g < g * L ∧ g * L < L * L)) := by
  refine ⟨?_, ?_⟩
  · intro n lam e T hT hlam he
    have hsplit : (Finset.univ.filter (fun i : Fin n => T ≤ lam i)) =
        (Finset.univ.filter (fun i : Fin n => ¬ lam i < T)) := by
      apply Finset.filter_congr
      intro i _
      exact not_lt.symm
    have h1 : (Finset.univ : Finset (Fin n)).sum e =
        (Finset.univ.filter (fun i : Fin n => lam i < T)).sum e +
        (Finset.univ.filter (fun i : Fin n => T ≤ lam i)).sum e := by
      rw [hsplit, Finset.sum_filter_add_sum_filter_not]
    have h2 : T * (Finset.univ.filter (fun i : Fin n => T ≤ lam i)).sum e ≤
        (Finset.univ : Finset (Fin n)).sum (fun i => lam i * e i) := by
      rw [Finset.mul_sum]
      calc (Finset.univ.filter (fun i : Fin n => T ≤ lam i)).sum (fun i => T * e i)
          ≤ (Finset.univ.filter (fun i : Fin n => T ≤ lam i)).sum (fun i => lam i * e i) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [Finset.mem_filter] at hi
            exact mul_le_mul_of_nonneg_right hi.2 (he i)
        _ ≤ (Finset.univ : Finset (Fin n)).sum (fun i => lam i * e i) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro i _ _
            exact mul_nonneg (hlam i) (he i)
    refine ⟨h1, h2, ?_⟩
    rw [h1, mul_add]
    linarith
  · intro g L hg hgL
    constructor <;> nlinarith
