import PEqualNP.Defs

open MvPolynomial in
theorem PEqualNP.Outside.L_lib_7397 : ∀ (R : Type) [CommRing R] (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = adj v u) →
  ∀ (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R),
    let X (v : Fin n) : MvPolynomial (Fin n) R := MvPolynomial.X v
    let C (r : R) : MvPolynomial (Fin n) R := MvPolynomial.C r
    let F1 : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) - (1 : MvPolynomial (Fin n) R)))
    let F2 : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ) - (1 : MvPolynomial (Fin n) R))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) - X v))
    (MvPolynomial.eval (fun _ : Fin n => (0 : R)) F2 =
      - (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
          (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
            if u.val < v.val ∧ adj u v = true then c u v else (0 : R)))) ∧
    (MvPolynomial.eval (fun _ : Fin n => (0 : R)) F1 =
      - (Finset.univ : Finset (Fin n)).sum (fun v : Fin n => q v)) ∧
    (F2 = C lam →
      (∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R)) →
      lam = (0 : R)) ∧
    (F1 = C lam →
      (∀ u v : Fin n, u.val < v.val → adj u v = true → d u v u + d u v v = (0 : R)) →
      (∀ v : Fin n, q v +
        (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
          if u.val < v.val ∧ adj u v = true then d u v v
          else if v.val < u.val ∧ adj v u = true then d v u v
          else (0 : R)) = (0 : R)) →
      lam = (0 : R)) := by
  intro R inst n adj _ _ c d q lam
  dsimp only
  let edge : Fin n → Fin n → Prop := fun u v => u.val < v.val ∧ adj u v = true
  let (u v : Fin n) : Decidable (edge u v) :=
    inferInstanceAs (Decidable (u.val < v.val ∧ adj u v = true))
  let inc : Fin n → R := fun v => ∑ u, if edge u v then d u v v else if edge v u then d v u v else 0
  let f1 : MvPolynomial (Fin n) R :=
    (∑ u, ∑ v, if edge u v then
      (C (c u v) + ∑ w, C (d u v w) * X w) * (X u ^ 2 + X u * X v + X v ^ 2) else 0) +
      ∑ v, C (q v) * (X v ^ 3 - 1)
  let f2 : MvPolynomial (Fin n) R :=
    (∑ u, ∑ v, if edge u v then
      (C (c u v) + ∑ w, C (d u v w) * X w) * (X u ^ 2 + X u * X v + X v ^ 2 - 1) else 0) +
      ∑ v, C (q v) * (X v ^ 3 - X v)
  let ev : MvPolynomial (Fin n) R →+* R := eval (fun _ => 0)
  have he2 : ev f2 = -(∑ u, ∑ v, if edge u v then c u v else (0 : R)) := by
    simp only [ev, f2, map_add, map_sum, map_mul, map_sub, map_pow, eval_C, eval_X,
      zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, Finset.sum_const_zero, add_zero, sub_self]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : edge u v <;> simp [h]
  have he1 : ev f1 = -(∑ v, q v) := by
    simp only [ev, f1, map_add, map_sum, map_mul, map_sub, map_pow, map_one, eval_C, eval_X,
      zero_pow (by decide : (3 : ℕ) ≠ 0), zero_sub, mul_neg_one]
    rw [Finset.sum_neg_distrib]
    suffices (∑ u, ∑ v, eval (fun _ : Fin n => (0 : R))
        (if edge u v then (C (c u v) + ∑ w, C (d u v w) * X w) *
          (X u ^ 2 + X u * X v + X v ^ 2) else 0)) = 0 by rw [this, zero_add]
    exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
      by_cases h : edge u v <;> simp [h]
  have hinc : (∑ v, inc v) = ∑ u, ∑ v, if edge u v then d u v u + d u v v else 0 := by
    calc
      _ = ∑ v, ∑ u, ((if edge u v then d u v v else 0) + (if edge v u then d v u v else 0)) := by
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro u _
        by_cases huv : edge u v
        · have hvu : ¬ edge v u := by
            intro hvu
            exact (Nat.lt_asymm huv.1 hvu.1)
          simp [huv, hvu]
        · simp [huv]
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun v u => if edge u v then d u v v else 0)]
        rw [add_comm]
        simp_rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : edge u v <;> simp [h]
  refine ⟨he2, he1, ?_, ?_⟩
  · intro h hc
    have hz : (∑ u, ∑ v, if edge u v then c u v else (0 : R)) = 0 := by
      exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
        by_cases e : edge u v
        · simp [e, hc u v e.1 e.2]
        · simp [e]
    have hh := congrArg ev (show f2 = C lam from h)
    rw [he2, hz, neg_zero] at hh
    simpa [ev] using hh.symm
  · intro h hd hq
    have hz : (∑ v, inc v) = 0 := by
      rw [hinc]
      exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
        by_cases e : edge u v
        · simp only [e, ite_true]
          exact hd u v e.1 e.2
        · simp [e]
    have hb : (∑ v, (q v + inc v)) = 0 :=
      Finset.sum_eq_zero fun v _ => hq v
    rw [Finset.sum_add_distrib, hz, add_zero] at hb
    have hh := congrArg ev (show f1 = C lam from h)
    rw [he1, hb, neg_zero] at hh
    simpa [ev] using hh.symm

