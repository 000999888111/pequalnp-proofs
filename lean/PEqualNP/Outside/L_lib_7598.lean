import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7598 : (∀ {K : Type} [Field K] (r n m : ℕ)
  (f : Fin r → MvPolynomial (Fin n) K)
  (g : Fin n → MvPolynomial (Fin m) K)
  (a : Fin m → K),
  Matrix.rank (Matrix.of (fun (k : Fin r) (j : Fin m) =>
    MvPolynomial.eval a (MvPolynomial.pderiv j (MvPolynomial.bind₁ g (f k))))) ≤
  Matrix.rank (Matrix.of (fun (i : Fin n) (j : Fin m) =>
    MvPolynomial.eval a (MvPolynomial.pderiv j (g i))))) := by
  intro K _ r n m f g a

  have hchain : ∀ (p : MvPolynomial (Fin n) K) (j : Fin m), MvPolynomial.pderiv j (MvPolynomial.bind₁ g p) =
      ∑ i : Fin n, MvPolynomial.bind₁ g (MvPolynomial.pderiv i p) * MvPolynomial.pderiv j (g i) := by
    intro p j
    induction p using MvPolynomial.induction_on with
    | C c =>

      clear * -
      simp_all only [MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, MvPolynomial.derivation_C, map_zero, zero_mul,
      Finset.sum_const_zero]
    | add p q hp hq =>

      have hadd : ∑ i : Fin n, MvPolynomial.bind₁ g (MvPolynomial.pderiv i (p + q)) * MvPolynomial.pderiv j (g i) =
          (∑ i : Fin n, MvPolynomial.bind₁ g (MvPolynomial.pderiv i p) * MvPolynomial.pderiv j (g i)) + ∑ i : Fin n, MvPolynomial.bind₁ g (MvPolynomial.pderiv i q) * MvPolynomial.pderiv j (g i) := by
        clear * -
        simp [add_mul, Finset.sum_add_distrib]

      clear * - hp hq hadd
      simp_all only [map_add]
    | mul_X p i₀ ih =>

      have hL : MvPolynomial.pderiv j (MvPolynomial.bind₁ g (p * MvPolynomial.X i₀)) =
          MvPolynomial.pderiv j (MvPolynomial.bind₁ g p) * g i₀ + MvPolynomial.bind₁ g p * MvPolynomial.pderiv j (g i₀) := by
        clear * -
        simp_all only [map_mul, MvPolynomial.bind₁_X_right, Derivation.leibniz, smul_eq_mul]
        (ring_nf)

      have hpd : ∀ i : Fin n, MvPolynomial.bind₁ g (MvPolynomial.pderiv i (p * MvPolynomial.X i₀)) =
          MvPolynomial.bind₁ g (MvPolynomial.pderiv i p) * g i₀ + MvPolynomial.bind₁ g p * MvPolynomial.bind₁ g (MvPolynomial.pderiv i (MvPolynomial.X i₀)) := by
        clear * -
        intro i
        simp_all only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, MvPolynomial.bind₁_X_right]
        (ring_nf)

      have hX : ∀ i : Fin n, MvPolynomial.bind₁ g (MvPolynomial.pderiv i (MvPolynomial.X i₀ : MvPolynomial (Fin n) K)) = if i = i₀ then 1 else 0 := by
        clear * -
        aesop

      have hsplit : ∑ i : Fin n, MvPolynomial.bind₁ g (MvPolynomial.pderiv i (p * MvPolynomial.X i₀)) * MvPolynomial.pderiv j (g i) =
          (∑ i : Fin n, MvPolynomial.bind₁ g (MvPolynomial.pderiv i p) * MvPolynomial.pderiv j (g i) * g i₀) + ∑ i : Fin n, MvPolynomial.bind₁ g p * MvPolynomial.bind₁ g (MvPolynomial.pderiv i (MvPolynomial.X i₀)) * MvPolynomial.pderiv j (g i) := by
        clear * - hpd
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hpd]; ring

      have hfactor : ∑ i : Fin n, MvPolynomial.bind₁ g (MvPolynomial.pderiv i p) * MvPolynomial.pderiv j (g i) * g i₀ =
          (∑ i : Fin n, MvPolynomial.bind₁ g (MvPolynomial.pderiv i p) * MvPolynomial.pderiv j (g i)) * g i₀ := by
        clear * -
        (ring_nf)
        (ring_nf)
        (grind only [Finset.mul_sum])

      have hdelta : ∑ i : Fin n, MvPolynomial.bind₁ g p * MvPolynomial.bind₁ g (MvPolynomial.pderiv i (MvPolynomial.X i₀)) * MvPolynomial.pderiv j (g i) =
          MvPolynomial.bind₁ g p * MvPolynomial.pderiv j (g i₀) := by
        clear * - hX
        simp_all only [MvPolynomial.pderiv_X, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]

      clear * - ih hL hsplit hfactor hdelta
      simp_all only [map_mul, MvPolynomial.bind₁_X_right, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, map_add]

  have hentry : ∀ (k : Fin r) (j : Fin m), MvPolynomial.eval a (MvPolynomial.pderiv j (MvPolynomial.bind₁ g (f k))) =
      ∑ i : Fin n, MvPolynomial.eval a (MvPolynomial.bind₁ g (MvPolynomial.pderiv i (f k))) * MvPolynomial.eval a (MvPolynomial.pderiv j (g i)) := by
    intro k j
    simp_all only [map_sum, map_mul]

  have hfac : Matrix.of (fun (k : Fin r) (j : Fin m) => MvPolynomial.eval a (MvPolynomial.pderiv j (MvPolynomial.bind₁ g (f k)))) =
      Matrix.of (fun (k : Fin r) (i : Fin n) => MvPolynomial.eval a (MvPolynomial.bind₁ g (MvPolynomial.pderiv i (f k)))) *
        Matrix.of (fun (i : Fin n) (j : Fin m) => MvPolynomial.eval a (MvPolynomial.pderiv j (g i))) := by
    clear * - hentry
    simp_all only
    (bound)

  have hrank : Matrix.rank (Matrix.of (fun (k : Fin r) (i : Fin n) => MvPolynomial.eval a (MvPolynomial.bind₁ g (MvPolynomial.pderiv i (f k)))) *
        Matrix.of (fun (i : Fin n) (j : Fin m) => MvPolynomial.eval a (MvPolynomial.pderiv j (g i)))) ≤
      Matrix.rank (Matrix.of (fun (i : Fin n) (j : Fin m) => MvPolynomial.eval a (MvPolynomial.pderiv j (g i)))) := by
    clear * -
    exact Matrix.rank_mul_le_right _ _

  clear * - hfac hrank
  simp_all only
