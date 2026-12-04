import PEqualNP.CircuitLowerBounds.RegularClique.Bound
import PEqualNP.CircuitLowerBounds.L021

open scoped Classical

theorem PEqualNP.CircuitLowerBounds.L299 :
∀ (m : ℕ), 6 ≤ m →
  let n := 32*m+1
  let U := (Finset.univ : Finset (Fin n)).powersetCard 2
  ∀ (b : ℕ) (w : Fin b → ↥U → ℝ) (cut : Fin b → ℝ) (c : Fin b → ℤ) (top : ℤ),
    (∀ g ∈ U.powersetCard (n.choose 2 / 2),
      (∀ x : Fin n, (g.filter (fun e => x∈e)).card = 16*m) →
      ((top ≤ ∑ j, c j * (if cut j ≤ ∑ e, w j e * (if e.val∈g then 1 else 0) then 1 else 0)) ↔
        ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (4*m), S.powersetCard 2 ⊆ g)) →
    (2 : ℤ)^m ≤ (2 * (∑ j, |c j|) * ((m:ℤ)+2))^2 :=
  PEqualNP.CircuitLowerBounds.RegularClique.Reduction.native PEqualNP.CircuitLowerBounds.L021

#print axioms PEqualNP.CircuitLowerBounds.L299
