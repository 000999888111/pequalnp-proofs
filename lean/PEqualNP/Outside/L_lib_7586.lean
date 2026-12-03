import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7586 :
∀ {R : Type} [CommRing R] (n k m : ℕ)
  (defP : Fin k → MvPolynomial (Fin n) R)
  (f : Fin m → MvPolynomial (Fin n) R)
  (A : Fin k → MvPolynomial (Fin n ⊕ Fin k) R)
  (B : Fin m → MvPolynomial (Fin n ⊕ Fin k) R),
  Finset.univ.sum (fun j : Fin k =>
    A j * (MvPolynomial.X (Sum.inr j) - MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin k) (defP j))) +
  Finset.univ.sum (fun i : Fin m =>
    B i * MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin k) (f i)) = 1 →
  Finset.univ.sum (fun i : Fin m =>
    MvPolynomial.bind₁ (Sum.elim MvPolynomial.X defP) (B i) * f i) = 1 := by
  intro R _ n k m defP f A B h
  have h1 := congrArg (MvPolynomial.bind₁ (Sum.elim MvPolynomial.X defP)) h
  have hren : ∀ p : MvPolynomial (Fin n) R,
      MvPolynomial.bind₁ (Sum.elim MvPolynomial.X defP) (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin k) p) = p := by
    intro p
    rw [MvPolynomial.bind₁_rename]
    simpa [Function.comp_def] using MvPolynomial.bind₁_X_left p
  simp only [map_add, map_sum, map_mul, map_sub, map_one, MvPolynomial.bind₁_X_right, Sum.elim_inr,
    hren, sub_self, mul_zero, Finset.sum_const_zero, zero_add] at h1
  exact h1
