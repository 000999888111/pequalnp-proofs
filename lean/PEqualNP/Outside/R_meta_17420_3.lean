import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17420_3
    (hNoCentreless :
      let x1 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) [((0 : ℕ), (9 : ℕ)), ((0 : ℕ), (10 : ℕ)), ((1 : ℕ), (4 : ℕ)), ((1 : ℕ), (8 : ℕ)), ((2 : ℕ), (5 : ℕ)), ((2 : ℕ), (10 : ℕ)), ((3 : ℕ), (6 : ℕ)), ((3 : ℕ), (7 : ℕ)), ((4 : ℕ), (8 : ℕ)), ((4 : ℕ), (10 : ℕ)), ((5 : ℕ), (8 : ℕ)), ((5 : ℕ), (9 : ℕ)), ((6 : ℕ), (7 : ℕ)), ((6 : ℕ), (10 : ℕ)), ((7 : ℕ), (9 : ℕ)), ((8 : ℕ), (9 : ℕ))];
      ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit) (x9 : ℕ) (x14 x16 : Finset (Fin (11 : ℕ))),
        have x7 : Finset (Sym2 (Fin (11 : ℕ))) := PEqualNP.TopForm.Ustar x1 x2;
        x2.size ≤ (21 : ℕ) →
        PEqualNP.TopForm.IsLeastAO x1 x2 →
        PEqualNP.TopForm.TopForm x1 x2 →
        PEqualNP.TopForm.centreless x1 x2 = ∅ →
        (2 : ℕ) ≤ (PEqualNP.TopForm.junk x1 x2).card →
        x9 ≤ (2 : ℕ) →
        (PEqualNP.TopForm.junk x1 x2).card + (PEqualNP.TopForm.orN x1 x2 \ PEqualNP.TopForm.lam x1 x2).card = x7.card + x9 →
        x9 + (1 : ℕ) ≤ x7.card →
        x14.card = x9 + (5 : ℕ) →
        x16 ⊆ x14 →
        x16.card = (4 : ℕ) →
        (∀ x17 ∈ x16, ∀ x19 ∈ x16, ¬x1.Adj x17 x19) →
        ∃ x17 ∈ x14, ∃ x18 ∈ x14, x1.Adj x17 x18 ∧ s(x17, x18) ∉ x7)
    (hHasCentreless :
      let x1 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) [((0 : ℕ), (9 : ℕ)), ((0 : ℕ), (10 : ℕ)), ((1 : ℕ), (4 : ℕ)), ((1 : ℕ), (8 : ℕ)), ((2 : ℕ), (5 : ℕ)), ((2 : ℕ), (10 : ℕ)), ((3 : ℕ), (6 : ℕ)), ((3 : ℕ), (7 : ℕ)), ((4 : ℕ), (8 : ℕ)), ((4 : ℕ), (10 : ℕ)), ((5 : ℕ), (8 : ℕ)), ((5 : ℕ), (9 : ℕ)), ((6 : ℕ), (7 : ℕ)), ((6 : ℕ), (10 : ℕ)), ((7 : ℕ), (9 : ℕ)), ((8 : ℕ), (9 : ℕ))];
      ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit) (x9 : ℕ) (x14 x16 : Finset (Fin (11 : ℕ))),
        have x7 : Finset (Sym2 (Fin (11 : ℕ))) := PEqualNP.TopForm.Ustar x1 x2;
        have x8 : ℕ := (2 : ℕ) * (PEqualNP.TopForm.centreless x1 x2).card + (PEqualNP.TopForm.junk x1 x2).card + (PEqualNP.TopForm.orN x1 x2 \ PEqualNP.TopForm.lam x1 x2).card;
        x2.size ≤ (21 : ℕ) →
        PEqualNP.TopForm.IsLeastAO x1 x2 →
        PEqualNP.TopForm.TopForm x1 x2 →
        (1 : ℕ) ≤ (PEqualNP.TopForm.centreless x1 x2).card →
        (2 : ℕ) ≤ (PEqualNP.TopForm.junk x1 x2).card →
        (2 : ℕ) ≤ x7.card →
        x9 ≤ (2 : ℕ) →
        x8 = x7.card + x9 →
        x9 + (1 : ℕ) ≤ x7.card →
        x14.card = x9 + (5 : ℕ) →
        x16 ⊆ x14 →
        x16.card = (4 : ℕ) →
        (∀ x17 ∈ x16, ∀ x19 ∈ x16, ¬x1.Adj x17 x19) →
        ∃ x17 ∈ x14, ∃ x18 ∈ x14, x1.Adj x17 x18 ∧ s(x17, x18) ∉ x7) :
    let x1 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) [((0 : ℕ), (9 : ℕ)), ((0 : ℕ), (10 : ℕ)), ((1 : ℕ), (4 : ℕ)), ((1 : ℕ), (8 : ℕ)), ((2 : ℕ), (5 : ℕ)), ((2 : ℕ), (10 : ℕ)), ((3 : ℕ), (6 : ℕ)), ((3 : ℕ), (7 : ℕ)), ((4 : ℕ), (8 : ℕ)), ((4 : ℕ), (10 : ℕ)), ((5 : ℕ), (8 : ℕ)), ((5 : ℕ), (9 : ℕ)), ((6 : ℕ), (7 : ℕ)), ((6 : ℕ), (10 : ℕ)), ((7 : ℕ), (9 : ℕ)), ((8 : ℕ), (9 : ℕ))]; ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit),   x2.size ≤ (21 : ℕ) →     PEqualNP.TopForm.IsLeastAO x1 x2 →       PEqualNP.TopForm.TopForm x1 x2 →         (2 : ℕ) ≤ (PEqualNP.TopForm.junk x1 x2).card →           have x7 : Finset (Sym2 (Fin (11 : ℕ))) := PEqualNP.TopForm.Ustar x1 x2;           have x8 : ℕ := (2 : ℕ) * (PEqualNP.TopForm.centreless x1 x2).card + (PEqualNP.TopForm.junk x1 x2).card + (PEqualNP.TopForm.orN x1 x2 \ PEqualNP.TopForm.lam x1 x2).card;           ∀ x9 ≤ (2 : ℕ), x8 = x7.card + x9 → x8 < (2 : ℕ) * x7.card → [(1 : ℕ), (2 : ℕ), (3 : ℕ), (5 : ℕ), (8 : ℕ), (12 : ℕ), (16 : ℕ)].getD x9 (0 : ℕ) ≤ x7.card → ∀ (x14 : Finset (Fin (11 : ℕ))), x14.card = x9 + (5 : ℕ) → (∃ x16 ⊆ x14, x16.card = (4 : ℕ) ∧ ∀ x17 ∈ x16, ∀ x19 ∈ x16, ¬x1.Adj x17 x19) → ∃ x17 ∈ x14, ∃ x18 ∈ x14, x1.Adj x17 x18 ∧ s(x17, x18) ∉ x7 := by
  intro x1 C hSz hLeast hTF hJ2 U x8 d hdLe2 hEq hLt2 _ S hScard hInd
  obtain ⟨I, hIsub, hIcard, hIind⟩ := hInd
  have hdU : d + 1 ≤ U.card := by omega
  rcases Nat.eq_zero_or_pos (PEqualNP.TopForm.centreless x1 C).card with hC0 | hCpos
  · have hCemp : PEqualNP.TopForm.centreless x1 C = ∅ := Finset.card_eq_zero.mp hC0
    have hEq' : (PEqualNP.TopForm.junk x1 C).card + (PEqualNP.TopForm.orN x1 C \ PEqualNP.TopForm.lam x1 C).card = U.card + d := by
      have h8def : x8 = 2 * (PEqualNP.TopForm.centreless x1 C).card + (PEqualNP.TopForm.junk x1 C).card + (PEqualNP.TopForm.orN x1 C \ PEqualNP.TopForm.lam x1 C).card := rfl
      omega
    exact hNoCentreless C d S I hSz hLeast hTF hCemp hJ2 hdLe2 hEq' hdU hScard hIsub hIcard hIind
  · have hU2 : 2 ≤ U.card := by
      have h8def : x8 = 2 * (PEqualNP.TopForm.centreless x1 C).card + (PEqualNP.TopForm.junk x1 C).card + (PEqualNP.TopForm.orN x1 C \ PEqualNP.TopForm.lam x1 C).card := rfl
      omega
    exact hHasCentreless C d S I hSz hLeast hTF hCpos hJ2 hU2 hdLe2 hEq hdU hScard hIsub hIcard hIind
