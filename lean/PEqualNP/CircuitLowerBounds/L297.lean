import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Bound

theorem PEqualNP.CircuitLowerBounds.L297 :
∀ (t : ℕ), 1 ≤ t →
  let d : ℕ := 3^t
  let n : ℕ := 61*9^t
  let U := (Finset.univ : Finset (Fin n)).powersetCard 2
  ∀ (m : ℕ) (w : Fin m → ↥U → ℤ) (cut : Fin m → ℤ),
    (∀ g ∈ U.powersetCard (n.choose 2 / 2),
      (∀ x : Fin n, (g.filter (fun e => x∈e)).card = (n-1)/2) →
      ((∃ j, cut j ≤ ∑ e, w j e * (if e.val∈g then 1 else 0)) ↔
        ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (5*d), S.powersetCard 2 ⊆ g)) →
    16^d ≤ m :=
  PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.regular_or_cover_297

#print axioms PEqualNP.CircuitLowerBounds.L297
