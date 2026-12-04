import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18537 : ((∀ lam k g : ℤ, 0 < g →
  let D : ℤ := (lam + k) * (lam + k) + g * g;
  g * g ≤ D ∧
  (D = g * g ↔ lam + k = 0) ∧
  (D ≤ 2 * g * g ↔ (lam + k) * (lam + k) ≤ g * g) ∧
  (lam + k ≠ 0 → g * g * D < D * D) ∧
  (∀ m : ℤ, 0 ≤ m → m * g * g ≤ (lam + k) * (lam + k) →
    (m + 1) * g * g ≤ D ∧ (m + 1) * (m + 1) * g * g * g * g ≤ D * D)) ∧
(∀ (n : ℕ) (lam e : Fin n → ℤ) (k g : ℤ),
  0 < g → (∀ i : Fin n, 0 ≤ e i) →
  let E_in : ℤ := (Finset.univ.filter (fun i : Fin n => (lam i + k) * (lam i + k) ≤ g * g)).sum e;
  let E_out : ℤ := (Finset.univ.filter (fun i : Fin n => g * g < (lam i + k) * (lam i + k))).sum e;
  let W_in : ℤ := (Finset.univ.filter (fun i : Fin n => (lam i + k) * (lam i + k) ≤ g * g)).sum
    (fun i => e i * ((lam i + k) * (lam i + k) + g * g));
  let W_out : ℤ := (Finset.univ.filter (fun i : Fin n => g * g < (lam i + k) * (lam i + k))).sum
    (fun i => e i * ((lam i + k) * (lam i + k) + g * g));
  E_in + E_out = (Finset.univ : Finset (Fin n)).sum e ∧
  W_in ≤ 2 * g * g * E_in ∧
  2 * g * g * E_out ≤ W_out)) := by
  refine ⟨?_, ?_⟩
  · intro lam k g hg
    dsimp only
    have hs : 0 ≤ (lam + k) * (lam + k) := mul_self_nonneg _
    have hg2 : 0 < g * g := mul_pos hg hg
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · constructor
      · intro h
        have h0 : (lam + k) * (lam + k) = 0 := by linarith
        exact mul_self_eq_zero.mp h0
      · intro h
        rw [h]
        ring
    · constructor <;> intro h <;> linarith
    · intro h
      have hs' : 0 < (lam + k) * (lam + k) := mul_self_pos.mpr h
      nlinarith [mul_pos hs' (by linarith : (0:ℤ) < (lam + k) * (lam + k) + g * g)]
    · intro m hm hmg
      have h1 : (m + 1) * g * g ≤ (lam + k) * (lam + k) + g * g := by nlinarith
      refine ⟨h1, ?_⟩
      have h0 : 0 ≤ (m + 1) * g * g := by positivity
      nlinarith [mul_le_mul h1 h1 h0 (by linarith)]
  · intro n lam e k g hg he
    dsimp only
    have hg2 : 0 < g * g := mul_pos hg hg
    refine ⟨?_, ?_, ?_⟩
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => (lam i + k) * (lam i + k) ≤ g * g) e]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp [not_le]
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      nlinarith [he i]
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      nlinarith [he i]
