import PEqualNP.Library.NotProfileArity

theorem PEqualNP.Library.L3402 :
∀ (t b : ℕ) (a : Fin t → ℕ) (f : ∀ i : Fin t, (Fin (a i) → Bool) → Bool),
  (∀ i, Monotone (f i)) →
  (∀ i, ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.NotBracket.notCount C ≤ 0 ∧
    C.size ≤ 3 * 2^b - 2 ∧ ∀ x, C.eval (List.ofFn x) = f i x) →
  (b+1)^t ≤ ∏ i, a i :=
  NotProfileComposition.arityProduct
