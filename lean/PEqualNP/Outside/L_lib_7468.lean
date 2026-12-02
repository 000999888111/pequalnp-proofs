import Mathlib.Algebra.MvPolynomial.Degrees

namespace PEqualNP.Outside.L_lib_7468

private noncomputable def edgeExponent {n : ℕ} (u v : Fin n) : Fin n →₀ ℕ :=
  Finsupp.single u 2 + Finsupp.single v 1

private lemma edgeExponent_eq_iff {n : ℕ} {a b u v : Fin n} :
    edgeExponent a b = edgeExponent u v ↔ a = u ∧ b = v := by
  constructor
  · intro h
    have ha : a = u := by
      by_contra hne
      have haEval := DFunLike.congr_fun h a
      by_cases hba : b = a <;> by_cases hva : v = a <;>
        simp [edgeExponent, Finsupp.add_apply, Finsupp.single_apply,
          Ne.symm hne, hba, hva] at haEval
    subst a
    refine ⟨rfl, ?_⟩
    have hsingle : Finsupp.single b (1 : ℕ) = Finsupp.single v 1 := add_left_cancel h
    by_contra hne
    have hbEval := DFunLike.congr_fun hsingle b
    simp [Finsupp.single_apply, Ne.symm hne] at hbEval
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma edgeCoeff {n : ℕ} {R : Type} [CommRing R] {a b u v : Fin n}
    (huv : u < v) (hab : a < b) (c : R) :
    (MvPolynomial.C c *
      (MvPolynomial.X a ^ 2 * MvPolynomial.X b + MvPolynomial.X a * MvPolynomial.X b ^ 2)).coeff
        (edgeExponent u v) =
      if a = u ∧ b = v then c else 0 := by
  have hreverse : Finsupp.single a 1 + Finsupp.single b 2 ≠ edgeExponent u v := by
    rw [add_comm]
    change edgeExponent b a ≠ edgeExponent u v
    intro he
    obtain ⟨rfl, rfl⟩ := edgeExponent_eq_iff.mp he
    exact (not_lt_of_gt huv) hab
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_add,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.coeff_monomial, if_neg hreverse, add_zero]
  change c * (if edgeExponent a b = edgeExponent u v then 1 else 0) = _
  by_cases h : a = u ∧ b = v
  · rw [if_pos (edgeExponent_eq_iff.mpr h), if_pos h, mul_one]
  · rw [if_neg (fun he => h (edgeExponent_eq_iff.mp he)), if_neg h, mul_zero]

end PEqualNP.Outside.L_lib_7468

theorem PEqualNP.Outside.L_lib_7468 : ∀ (n : ℕ) (R : Type) [CommRing R] (adj : Fin n → Fin n → Prop),
  (∀ u, ¬ adj u u) → (∀ u v, adj u v → adj v u) →
  ∀ (B : Fin n → Fin n → R),
    (∀ u v, B u v = B v u) →
    (∀ u v, ¬ adj u v → B u v = 0) →
    let P : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u =>
        ((Finset.univ : Finset (Fin n)).filter (fun v => u < v)).sum (fun v =>
          MvPolynomial.C (B u v) * (MvPolynomial.X u ^ 2 * MvPolynomial.X v + MvPolynomial.X u * MvPolynomial.X v ^ 2)))
    P.totalDegree ≤ 2 →
    ∀ u v : Fin n, B u v = 0 := by
  intro n R _ adj hloop _ B hsym hsupp P hdegree
  have hforward : ∀ u v : Fin n, u < v → B u v = 0 := by
    intro u v huv
    let d := PEqualNP.Outside.L_lib_7468.edgeExponent u v
    have hcoeff : P.coeff d = B u v := by
      dsimp only [P]
      simp_rw [MvPolynomial.coeff_sum]
      dsimp only [d]
      rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
      · rw [Finset.sum_eq_single_of_mem v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)]
        · rw [PEqualNP.Outside.L_lib_7468.edgeCoeff huv huv, if_pos ⟨rfl, rfl⟩]
        · intro b hb hne
          rw [PEqualNP.Outside.L_lib_7468.edgeCoeff huv (Finset.mem_filter.mp hb).2,
            if_neg (fun h => hne h.2)]
      · intro a _ hne
        apply Finset.sum_eq_zero
        intro b hb
        rw [PEqualNP.Outside.L_lib_7468.edgeCoeff huv (Finset.mem_filter.mp hb).2,
          if_neg (fun h => hne h.1)]
    have hexp : d.sum (fun _ e => e) = 3 := by
      exact Finsupp.sum_single_add_single u v 2 1 (fun _ e => e) huv.ne (fun _ => rfl)
    rw [← hcoeff]
    apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    change P.totalDegree < d.sum (fun _ e => e)
    rw [hexp]
    exact Nat.lt_succ_of_le hdegree
  intro u v
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact hforward u v huv
  · exact hsupp u u (hloop u)
  · exact (hsym u v).trans (hforward v u hvu)
