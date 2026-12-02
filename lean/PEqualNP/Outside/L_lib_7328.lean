import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7328_aux

open MvPolynomial

def Inv {n k : ℕ} (Q : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) (ZMod 2))) : Prop :=
  (∀ r c : Fin k, c < r → Q r c = 0) ∧ (∀ u : Fin k, Q u u = 1) ∧
  (∀ r c : Fin k, r ≤ c → (Q r c).totalDegree ≤ c.val - r.val)

theorem inv_one {n k : ℕ} : Inv (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) (ZMod 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r c h
    exact Matrix.one_apply_ne (ne_of_lt h).symm
  · intro u
    exact Matrix.one_apply_eq u
  · intro r c _
    by_cases h : r = c
    · subst h
      rw [Matrix.one_apply_eq, totalDegree_one]
      exact Nat.zero_le _
    · rw [Matrix.one_apply_ne h, totalDegree_zero]
      exact Nat.zero_le _

theorem inv_mul {n k : ℕ} (M Q : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) (ZMod 2)))
    (hM : (∀ i1 j1 : Fin k, j1 < i1 → M i1 j1 = (0 : MvPolynomial (Fin n) (ZMod 2))) ∧
      (∀ d1 : Fin k, M d1 d1 = (1 : MvPolynomial (Fin n) (ZMod 2))) ∧
      (∀ i2 j2 : Fin k, i2 < j2 → (M i2 j2).totalDegree ≤ 1))
    (hQ : Inv Q) : Inv (M * Q) := by
  obtain ⟨hM0, hM1, hMd⟩ := hM
  obtain ⟨hQ0, hQ1, hQd⟩ := hQ
  refine ⟨?_, ?_, ?_⟩
  · intro r c h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t < r
    · rw [hM0 r t ht, zero_mul]
    · have hct : c < t := lt_of_lt_of_le h (not_lt.mp ht)
      rw [hQ0 t c hct, mul_zero]
  · intro u
    rw [Matrix.mul_apply, Finset.sum_eq_single u]
    · rw [hM1 u, hQ1 u, one_mul]
    · intro t _ htu
      rcases lt_or_gt_of_ne htu with h | h
      · rw [hM0 u t h, zero_mul]
      · rw [hQ0 t u h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ u) h
  · intro r c hrc
    rw [Matrix.mul_apply]
    refine le_trans (totalDegree_finsetSum _ _) ?_
    apply Finset.sup_le
    intro t _
    by_cases ht : t < r
    · rw [hM0 r t ht, zero_mul, totalDegree_zero]
      exact Nat.zero_le _
    by_cases hct : c < t
    · rw [hQ0 t c hct, mul_zero, totalDegree_zero]
      exact Nat.zero_le _
    have hrt : r ≤ t := not_lt.mp ht
    have htc : t ≤ c := not_lt.mp hct
    rcases eq_or_lt_of_le hrt with h | h
    · subst h
      rw [hM1, one_mul]
      exact hQd _ _ htc
    · refine le_trans (totalDegree_mul _ _) ?_
      have h1 := hMd r t h
      have h2 := hQd t c htc
      have h3 : r.val < t.val := h
      have h4 : t.val ≤ c.val := htc
      omega

theorem main_inv {n k : ℕ} (factors : List (Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) (ZMod 2))))
    (hf : ∀ M ∈ factors,
      (∀ i1 j1 : Fin k, j1 < i1 → M i1 j1 = (0 : MvPolynomial (Fin n) (ZMod 2))) ∧
      (∀ d1 : Fin k, M d1 d1 = (1 : MvPolynomial (Fin n) (ZMod 2))) ∧
      (∀ i2 j2 : Fin k, i2 < j2 → (M i2 j2).totalDegree ≤ 1)) :
    Inv factors.prod := by
  induction factors with
  | nil =>
    rw [List.prod_nil]
    exact inv_one
  | cons M rest ih =>
    rw [List.prod_cons]
    exact inv_mul M rest.prod (hf M (by simp)) (ih (fun M' hM' => hf M' (by simp [hM'])))

end PEqualNP.Outside.L_lib_7328_aux

theorem PEqualNP.Outside.L_lib_7328 : (∀ (n k : ℕ) (factors : List (Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) (ZMod 2)))),
  (∀ M ∈ factors,
    (∀ i1 j1 : Fin k, j1 < i1 → M i1 j1 = (0 : MvPolynomial (Fin n) (ZMod 2))) ∧
    (∀ d1 : Fin k, M d1 d1 = (1 : MvPolynomial (Fin n) (ZMod 2))) ∧
    (∀ i2 j2 : Fin k, i2 < j2 → (M i2 j2).totalDegree ≤ 1)) →
  let P : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) (ZMod 2)) := List.prod factors
  (∀ r1 c1 : Fin k, c1 < r1 → P r1 c1 = (0 : MvPolynomial (Fin n) (ZMod 2))) ∧
  (∀ u1 : Fin k, P u1 u1 = (1 : MvPolynomial (Fin n) (ZMod 2))) ∧
  (∀ r2 c2 : Fin k, r2 ≤ c2 → (P r2 c2).totalDegree ≤ c2.val - r2.val) ∧
  (∀ r3 c3 : Fin k, (P r3 c3).totalDegree ≤ k - 1)) := by
  intro n k factors hf
  obtain ⟨h0, h1, hd⟩ := PEqualNP.Outside.L_lib_7328_aux.main_inv factors hf
  dsimp only
  refine ⟨h0, h1, hd, ?_⟩
  intro r c
  by_cases h : c < r
  · rw [h0 r c h, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  · have h5 := hd r c (not_lt.mp h)
    have hc := c.isLt
    omega
