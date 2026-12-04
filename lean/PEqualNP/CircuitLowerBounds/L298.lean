import PEqualNP.CircuitLowerBounds.RegularParity.Projection
open scoped Classical

theorem PEqualNP.CircuitLowerBounds.L298 :
∀ (m : ℕ), 11 ≤ m →
  let n := 4*m+1
  let U := (Finset.univ : Finset (Fin n)).powersetCard 2
  ∀ (b : ℕ) (w : Fin b → ↥U → ℝ) (cut : Fin b → ℝ) (top : (Fin b → Bool) → Bool),
    (∀ g ∈ U.powersetCard (n.choose 2 / 2),
      (∀ x : Fin n, (g.filter (fun e => x∈e)).card = 2*m) →
      (top (fun j => decide (cut j ≤ ∑ e, w j e * (if e.val∈g then 1 else 0))) = true ↔
        ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, S.powersetCard 2 ⊆ g)) →
    2^(m-1) ≤ b * Nat.choose (m-1) ((m-1)/2) :=
  PEqualNP.CircuitLowerBounds.RegularParity.Sensitivity.regularParityFloor PEqualNP.CircuitLowerBounds.RegularParity.Embedding.builder

#print axioms PEqualNP.CircuitLowerBounds.L298
