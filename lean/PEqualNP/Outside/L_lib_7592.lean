import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7592 :
    ∀ {R : Type} [CommRing R] (n m D : ℕ)
      (g : Fin n → MvPolynomial (Fin m) R)
      (p : MvPolynomial (Fin n) R),
      (∀ i : Fin n, (g i).totalDegree ≤ D) →
      (MvPolynomial.bind₁ g p).totalDegree ≤ D * p.totalDegree := by
  intro R _ n m D g p hg
  have hsum_le : ∀ {α : Type} [DecidableEq α] (s : Finset α) (f : α → MvPolynomial (Fin m) R) (B : ℕ),
      (∀ a ∈ s, (f a).totalDegree ≤ B) → (s.sum f).totalDegree ≤ B := by
    intro α _ s f B
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (h a (Finset.mem_insert_self a s)) (ih (fun x hx => h x (Finset.mem_insert_of_mem hx))))
  have hprod_le : ∀ {α : Type} [DecidableEq α] (s : Finset α) (f : α → MvPolynomial (Fin m) R),
      (s.prod f).totalDegree ≤ s.sum (fun a => (f a).totalDegree) := by
    intro α _ s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
  have hpow_le : ∀ (q : MvPolynomial (Fin m) R) (k : ℕ), (q ^ k).totalDegree ≤ k * q.totalDegree := by
    intro q k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right ih _)
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply hsum_le
  intro d hd
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
  have h1 : (MvPolynomial.bind₁ g (MvPolynomial.C (p.coeff d)) *
      ∏ i ∈ d.support, MvPolynomial.bind₁ g (MvPolynomial.X i ^ d i)).totalDegree ≤
      (MvPolynomial.bind₁ g (MvPolynomial.C (p.coeff d))).totalDegree +
      (∏ i ∈ d.support, MvPolynomial.bind₁ g (MvPolynomial.X i ^ d i)).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  have hC : (MvPolynomial.bind₁ g (MvPolynomial.C (p.coeff d))).totalDegree = 0 := by
    rw [MvPolynomial.bind₁_C_right, MvPolynomial.totalDegree_C]
  rw [hC, zero_add] at h1
  refine h1.trans ((hprod_le d.support _).trans ?_)
  have hterm : ∀ i ∈ d.support,
      (MvPolynomial.bind₁ g (MvPolynomial.X i ^ d i)).totalDegree ≤ D * d i := fun i _ => by
    rw [map_pow, MvPolynomial.bind₁_X_right]
    exact (hpow_le (g i) (d i)).trans (by rw [mul_comm]; exact Nat.mul_le_mul_right (d i) (hg i))
  calc ∑ i ∈ d.support, (MvPolynomial.bind₁ g (MvPolynomial.X i ^ d i)).totalDegree
      ≤ ∑ i ∈ d.support, D * d i := Finset.sum_le_sum hterm
    _ = D * ∑ i ∈ d.support, d i := (Finset.mul_sum _ _ _).symm
    _ ≤ D * p.totalDegree := Nat.mul_le_mul_left D (MvPolynomial.le_totalDegree hd)
