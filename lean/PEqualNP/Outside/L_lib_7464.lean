import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing

namespace PEqualNP.Outside.L_lib_7464

open MvPolynomial

private lemma coeff_add_at {n : ℕ} {R : Type} [CommRing R]
    (d : Fin n →₀ ℕ) (p q : MvPolynomial (Fin n) R) :
    (p + q).coeff d = p.coeff d + q.coeff d :=
  (coeffAddMonoidHom d).map_add p q

private noncomputable def cherryDegree {n : ℕ} (u w : Fin n) : Fin n →₀ ℕ :=
  Finsupp.single u 2 + Finsupp.single w 1

private lemma cherryDegree_sum {n : ℕ} (u w : Fin n) :
    (cherryDegree u w).sum (fun _ e => e) = 3 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [cherryDegree, Finsupp.add_apply, Finset.sum_add_distrib,
    Finsupp.univ_sum_single_apply]

private lemma cherryDegree_eq {n : ℕ} {u w : Fin n} (huw : u ≠ w) (a b : Fin n) :
    cherryDegree a b = cherryDegree u w ↔ a = u ∧ b = w := by
  constructor
  · intro h
    have he := congrArg (fun d : Fin n →₀ ℕ => d u) h
    have ha : a = u := by
      by_contra hn
      by_cases hb : b = u <;>
        simp [cherryDegree, Finsupp.single_apply, hn, hb, huw.symm] at he
    subst a
    unfold cherryDegree at h
    have hs : Finsupp.single b (1 : ℕ) = Finsupp.single w 1 := add_left_cancel h
    exact ⟨rfl, Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) hs⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma threeDistinct_ne {n : ℕ} {u w a b z : Fin n} (huw : u ≠ w)
    (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b) :
    Finsupp.single z 1 + (Finsupp.single a 1 + Finsupp.single b 1) ≠ cherryDegree u w := by
  intro h
  have he := congrArg (fun d : Fin n →₀ ℕ => d u) h
  by_cases hz : z = u
  · subst z
    simp [cherryDegree, Finsupp.single_apply, hza.symm, hzb.symm, huw.symm] at he
  · by_cases ha : a = u
    · subst a
      simp [cherryDegree, Finsupp.single_apply, hz, hab.symm, huw.symm] at he
    · by_cases hb : b = u <;>
        simp [cherryDegree, Finsupp.single_apply, hz, ha, hb, huw.symm] at he

private lemma coeff_square {n : ℕ} {R : Type} [CommRing R] {u w : Fin n}
    (huw : u ≠ w) (a b : Fin n) :
    (X a ^ 2 * X b : MvPolynomial (Fin n) R).coeff (cherryDegree u w) =
      if a = u ∧ b = w then 1 else 0 := by
  rw [X_pow_eq_monomial]
  change (monomial (Finsupp.single a 2) (1 : R) * monomial (Finsupp.single b 1) 1).coeff
    (cherryDegree u w) = _
  rw [monomial_mul_monomial, mul_one, coeff_monomial]
  change (if cherryDegree a b = cherryDegree u w then (1 : R) else 0) = _
  simp only [cherryDegree_eq huw]

private lemma coeff_cherry_term {n : ℕ} {R : Type} [CommRing R]
    {u w a b z : Fin n} (huw : u ≠ w) (hab : a ≠ b) (k : R)
    (hzero : z = a ∨ z = b → k = 0) :
    (C k * (X z * (X a ^ 2 + X a * X b + X b ^ 2 - 1)) : MvPolynomial (Fin n) R).coeff
      (cherryDegree u w) =
      (if a = u ∧ z = w then k else 0) + (if b = u ∧ z = w then k else 0) := by
  by_cases hza : z = a
  · simp [hzero (Or.inl hza)]
  by_cases hzb : z = b
  · simp [hzero (Or.inr hzb)]
  have hm : (X z * (X a * X b) : MvPolynomial (Fin n) R).coeff (cherryDegree u w) = 0 := by
    simp only [X, monomial_mul_monomial, mul_one, coeff_monomial,
      if_neg (threeDistinct_ne huw hab hza hzb)]
  have hx : (X z : MvPolynomial (Fin n) R).coeff (cherryDegree u w) = 0 := by
    rw [coeff_X, if_neg]
    intro h
    have he := congrArg (fun d : Fin n →₀ ℕ => d u) h
    by_cases hz : z = u <;>
      simp [cherryDegree, Finsupp.single_apply, hz, huw.symm] at he
  simp only [mul_sub, mul_add, mul_one, coeff_C_mul, coeff_sub, coeff_add_at, hm, hx,
    sub_zero, add_zero, mul_comm (X z) (X a ^ 2), mul_comm (X z) (X b ^ 2), coeff_square huw,
    mul_ite, mul_one, mul_zero]

private lemma sum_ordered_pair {n : ℕ} {R : Type} [AddCommMonoid R]
    {a b : Fin n} (hab : a < b) (r : R) :
    ((Finset.univ : Finset (Fin n)).sum (fun i =>
      ((Finset.univ : Finset (Fin n)).filter (fun j => i < j)).sum (fun j =>
        if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then r else 0))) = r := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      simp [hj, ne_of_lt hab]
    · simp [hab]
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j hj
    have hrev : ¬ (i = b ∧ j = a) := by
      rintro ⟨rfl, rfl⟩
      exact (not_lt_of_ge hab.le) (Finset.mem_filter.mp hj).2
    simp [hi, hrev]
  · simp

end PEqualNP.Outside.L_lib_7464

theorem PEqualNP.Outside.L_lib_7464 : ∀ (n : ℕ) (R : Type) [CommRing R] (adj : Fin n → Fin n → Prop),
  (∀ u, ¬ adj u u) → (∀ u v, adj u v → adj v u) →
  (∀ u v w, adj u v → adj v w → ¬ adj u w) →
  (∀ u w v y, u ≠ w → adj u v → adj v w → adj u y → adj y w → v = y) →
  ∀ (A : Fin n → Fin n → Fin n → R) (B : Fin n → Fin n → R),
    (∀ u v w, A u v w = A v u w) →
    (∀ u v w, (¬ adj u v ∨ w = u ∨ w = v) → A u v w = 0) →
    (∀ u v, B u v = B v u) →
    (∀ u v, ¬ adj u v → B u v = 0) →
    let P : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u =>
        ((Finset.univ : Finset (Fin n)).filter (fun v => u < v)).sum (fun v =>
          MvPolynomial.C (B u v) * (MvPolynomial.X u ^ 2 * MvPolynomial.X v + MvPolynomial.X u * MvPolynomial.X v ^ 2) +
          (Finset.univ : Finset (Fin n)).sum (fun w =>
            MvPolynomial.C (A u v w) * (MvPolynomial.X w * (MvPolynomial.X u ^ 2 + MvPolynomial.X u * MvPolynomial.X v + MvPolynomial.X v ^ 2 - 1)))))
    P.totalDegree ≤ 2 →
    (∀ x y z : Fin n, ¬ adj x z → ¬ adj y z → A x y z = 0) →
    ∀ u v w : Fin n, adj u v → adj v w → A u v w = 0 := by
  intro n R _ adj hloop hsym htri hfour A B hAsym hA hBsym hB P hdeg hnch u v w huv hvw
  classical
  exact open MvPolynomial PEqualNP.Outside.L_lib_7464 in by
    by_cases huw : u = w
    · exact hA u v w (Or.inr (Or.inl huw.symm))
    have hnuw := htri u v w huv hvw
    have hBuw := hB u w hnuw
    have hBwu := hB w u (fun h => hnuw (hsym w u h))
    have hkeep (y : Fin n) : A u y w = if y = v then A u v w else 0 := by
      by_cases hy : y = v
      · simp [hy]
      rw [if_neg hy]
      by_cases huy : adj u y
      · exact hnch u y w hnuw (fun hyw => hy (hfour u w v y huw huv hvw huy hyw).symm)
      · exact hA u y w (Or.inl huy)
    have hpair (a b : Fin n) (hab : a < b) :
        (C (B a b) * (X a ^ 2 * X b + X a * X b ^ 2) +
          (Finset.univ : Finset (Fin n)).sum (fun z =>
            C (A a b z) * (X z * (X a ^ 2 + X a * X b + X b ^ 2 - 1)))).coeff (cherryDegree u w) =
          if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then A u v w else 0 := by
      have hBcoeff : (C (B a b) * (X a ^ 2 * X b + X a * X b ^ 2)).coeff
          (cherryDegree u w) = 0 := by
        rw [coeff_C_mul, coeff_add_at, mul_comm (X a) (X b ^ 2), coeff_square huw, coeff_square huw]
        by_cases h₁ : a = u ∧ b = w
        · have hz : B a b = 0 := by rwa [h₁.1, h₁.2]
          rw [hz, zero_mul]
        by_cases h₂ : b = u ∧ a = w
        · have hz : B a b = 0 := by rwa [h₂.1, h₂.2]
          rw [hz, zero_mul]
        · simp [h₁, h₂]
      rw [coeff_add_at, hBcoeff, zero_add, coeff_sum, Finset.sum_eq_single w]
      · rw [coeff_cherry_term huw (ne_of_lt hab) _ (fun h => hA a b w (Or.inr h))]
        by_cases ha : a = u
        · subst a
          simp [ne_of_gt hab, hkeep b]
        by_cases hb : b = u
        · subst b
          rw [hAsym a u w]
          simp [ha, hkeep a]
        · simp [ha, hb]
      · intro z _ hz
        rw [coeff_cherry_term huw (ne_of_lt hab) _ (fun h => hA a b z (Or.inr h))]
        simp [hz]
      · simp
    have hc : P.coeff (cherryDegree u w) = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change P.totalDegree < (cherryDegree u w).sum (fun _ e => e)
      rw [cherryDegree_sum]
      exact Nat.lt_succ_of_le hdeg
    have hc' : P.coeff (cherryDegree u w) = A u v w := by
      dsimp only [P]
      simp only [coeff_sum]
      calc
        _ = (Finset.univ : Finset (Fin n)).sum (fun a =>
            ((Finset.univ : Finset (Fin n)).filter (fun b => a < b)).sum (fun b =>
              if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then A u v w else 0)) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b hb
          exact hpair a b (Finset.mem_filter.mp hb).2
        _ = A u v w := by
          have hne : u ≠ v := by
            intro h
            subst v
            exact hloop u huv
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact sum_ordered_pair hlt _
          · simpa only [or_comm] using (sum_ordered_pair hgt (A u v w))
    exact hc'.symm.trans hc
