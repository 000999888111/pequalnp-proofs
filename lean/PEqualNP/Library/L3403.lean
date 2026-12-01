import PEqualNP.Library.NotProfileFirstDrop

theorem PEqualNP.Library.L3403 :
∀ (n r s q : ℕ) (f : (Fin n → Bool) → Bool),
  let fits := fun (m k u : ℕ) (h : (Fin m → Bool) → Bool) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ k ∧ C.size ≤ u ∧
      ∀ x, C.eval (List.ofFn x) = h x
  0 < q → Monotone f → fits n r s f →
  ¬ fits n 0 ((2*q)^r * (s+4*r+1)) f →
  ∃ (m u : ℕ) (h : (Fin m → Bool) → Bool), n ≤ m ∧ m < n+r ∧
    Monotone h ∧ fits m 1 u h ∧ ¬ fits m 0 (q*u) h :=
  NotProfileFirstDrop.firstDrop
