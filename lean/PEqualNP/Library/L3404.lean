import PEqualNP.Library.NotProfilePrescribedDrop

theorem PEqualNP.Library.L3404 :
∀ (n k d s q : ℕ) (f : (Fin n → Bool) → Bool),
  let fits := fun (m a b : ℕ) (h : (Fin m → Bool) → Bool) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ a ∧ C.size ≤ b ∧
      ∀ x, C.eval (List.ofFn x) = h x
  let U := q^(d+1) * (s+4*d) + ∑ i ∈ Finset.range d, q^(i+1) * (s+4*i)
  0 < q → Monotone f → fits n (k+d+1) s f → ¬ fits n k U f →
  ∃ (m u : ℕ) (h : (Fin m → Bool) → Bool), n ≤ m ∧ m ≤ n+d ∧ Monotone h ∧
    fits m (k+d+1-(m-n)) (s+4*(m-n)) h ∧ fits m (k+1) u h ∧ ¬ fits m k (q*u) h :=
  NotProfileFirstDrop.prescribedDrop
