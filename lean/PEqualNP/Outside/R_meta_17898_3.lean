import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17898_3
    (hAllActive :
      let x1 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) [((0 : ℕ), (9 : ℕ)), ((0 : ℕ), (10 : ℕ)), ((1 : ℕ), (4 : ℕ)), ((1 : ℕ), (8 : ℕ)), ((2 : ℕ), (5 : ℕ)), ((2 : ℕ), (10 : ℕ)), ((3 : ℕ), (6 : ℕ)), ((3 : ℕ), (7 : ℕ)), ((4 : ℕ), (8 : ℕ)), ((4 : ℕ), (10 : ℕ)), ((5 : ℕ), (8 : ℕ)), ((5 : ℕ), (9 : ℕ)), ((6 : ℕ), (7 : ℕ)), ((6 : ℕ), (10 : ℕ)), ((7 : ℕ), (9 : ℕ)), ((8 : ℕ), (9 : ℕ))];
      ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit) (x3 : Finset (Sym2 (Fin (11 : ℕ)))) (x4 : Finset ℕ),
        have x5 : Finset (Sym2 (Fin (11 : ℕ))) := PEqualNP.TopForm.Ustar x1 x2;
        have x6 : Finset ℕ := PEqualNP.TopForm.junk x1 x2;
        have x7 : ℕ → Finset (Sym2 (Fin (11 : ℕ))) := fun (x7 : ℕ) => x3 ∩ PEqualNP.TopForm.gammaE x1 x2 x7;
        x2.size ≤ (21 : ℕ) →
        PEqualNP.TopForm.IsLeastAO x1 x2 →
        PEqualNP.TopForm.TopForm x1 x2 →
        (2 : ℕ) ≤ x6.card →
        x3 ⊆ x5 →
        x4 ⊆ x6 →
        x3.card + x6.card = x5.card + x4.card →
        (∀ x15 ∈ x6 \ x4, Disjoint x3 (PEqualNP.TopForm.gammaE x1 x2 x15)) →
        (∀ x16 ∈ x3, ∃ x18 ∈ x4, x16 ∈ x7 x18) →
        (∀ x17 ∈ x4, (2 : ℕ) ≤ (x7 x17).card) →
        x4.Nonempty ∧ (3 : ℕ) ≤ x3.card ∧ x4.card + (1 : ℕ) < x3.card →
        (∀ x19 ∈ x4, ∀ x21 ∈ x7 x19, ∀ x23 ∈ x7 x19, ¬Disjoint x21.toFinset x23.toFinset) →
        x3.card ≤ (2 : ℕ) * (PEqualNP.TopForm.centreless x1 x2).card + x4.card + (PEqualNP.TopForm.orN x1 x2 \ PEqualNP.TopForm.lam x1 x2).card)
    (hHasIdle :
      let x1 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) [((0 : ℕ), (9 : ℕ)), ((0 : ℕ), (10 : ℕ)), ((1 : ℕ), (4 : ℕ)), ((1 : ℕ), (8 : ℕ)), ((2 : ℕ), (5 : ℕ)), ((2 : ℕ), (10 : ℕ)), ((3 : ℕ), (6 : ℕ)), ((3 : ℕ), (7 : ℕ)), ((4 : ℕ), (8 : ℕ)), ((4 : ℕ), (10 : ℕ)), ((5 : ℕ), (8 : ℕ)), ((5 : ℕ), (9 : ℕ)), ((6 : ℕ), (7 : ℕ)), ((6 : ℕ), (10 : ℕ)), ((7 : ℕ), (9 : ℕ)), ((8 : ℕ), (9 : ℕ))];
      ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit) (x3 : Finset (Sym2 (Fin (11 : ℕ)))) (x4 : Finset ℕ) (g0 : ℕ),
        have x5 : Finset (Sym2 (Fin (11 : ℕ))) := PEqualNP.TopForm.Ustar x1 x2;
        have x6 : Finset ℕ := PEqualNP.TopForm.junk x1 x2;
        have x7 : ℕ → Finset (Sym2 (Fin (11 : ℕ))) := fun (x7 : ℕ) => x3 ∩ PEqualNP.TopForm.gammaE x1 x2 x7;
        x2.size ≤ (21 : ℕ) →
        PEqualNP.TopForm.IsLeastAO x1 x2 →
        PEqualNP.TopForm.TopForm x1 x2 →
        (2 : ℕ) ≤ x6.card →
        x3 ⊆ x5 →
        x4 ⊆ x6 →
        x3.card + x6.card = x5.card + x4.card →
        g0 ∈ x4 ∧ x7 g0 = ∅ ∧ (2 : ℕ) ≤ x4.card ∧ (4 : ℕ) ≤ x3.card ∧ x4.card + (1 : ℕ) < x3.card →
        (∀ x15 ∈ x6 \ x4, Disjoint x3 (PEqualNP.TopForm.gammaE x1 x2 x15)) →
        (∀ x16 ∈ x3, ∃ x18 ∈ x4.erase g0, x16 ∈ x7 x18) →
        (∀ x17 ∈ x4, (x7 x17).card ≠ (1 : ℕ)) →
        (∀ x19 ∈ x4, ∀ x21 ∈ x7 x19, ∀ x23 ∈ x7 x19, ¬Disjoint x21.toFinset x23.toFinset) →
        x3.card ≤ (2 : ℕ) * (PEqualNP.TopForm.centreless x1 x2).card + x4.card + (PEqualNP.TopForm.orN x1 x2 \ PEqualNP.TopForm.lam x1 x2).card) :
    let x1 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) [((0 : ℕ), (9 : ℕ)), ((0 : ℕ), (10 : ℕ)), ((1 : ℕ), (4 : ℕ)), ((1 : ℕ), (8 : ℕ)), ((2 : ℕ), (5 : ℕ)), ((2 : ℕ), (10 : ℕ)), ((3 : ℕ), (6 : ℕ)), ((3 : ℕ), (7 : ℕ)), ((4 : ℕ), (8 : ℕ)), ((4 : ℕ), (10 : ℕ)), ((5 : ℕ), (8 : ℕ)), ((5 : ℕ), (9 : ℕ)), ((6 : ℕ), (7 : ℕ)), ((6 : ℕ), (10 : ℕ)), ((7 : ℕ), (9 : ℕ)), ((8 : ℕ), (9 : ℕ))]; ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit) (x3 : Finset (Sym2 (Fin (11 : ℕ)))) (x4 : Finset ℕ),   have x5 : Finset (Sym2 (Fin (11 : ℕ))) := PEqualNP.TopForm.Ustar x1 x2;   have x6 : Finset ℕ := PEqualNP.TopForm.junk x1 x2;   have x7 : ℕ → Finset (Sym2 (Fin (11 : ℕ))) := fun (x7 : ℕ) => x3 ∩ PEqualNP.TopForm.gammaE x1 x2 x7;   x2.size ≤ (21 : ℕ) → PEqualNP.TopForm.IsLeastAO x1 x2 → PEqualNP.TopForm.TopForm x1 x2 → (2 : ℕ) ≤ x6.card → x3 ⊆ x5 → x4 ⊆ x6 → x3.card + x6.card = x5.card + x4.card → (∀ x15 ∈ x6 \ x4, Disjoint x3 (PEqualNP.TopForm.gammaE x1 x2 x15)) → (∀ x16 ∈ x3, ∃ x18 ∈ x4, x16 ∈ x7 x18) → (∀ x17 ∈ x4, (x7 x17).card ≠ (1 : ℕ)) → x4.card + (1 : ℕ) < x3.card → (∀ x19 ∈ x4, ∀ x21 ∈ x7 x19, ∀ x23 ∈ x7 x19, ¬Disjoint x21.toFinset x23.toFinset) → x3.card ≤ (2 : ℕ) * (PEqualNP.TopForm.centreless x1 x2).card + x4.card + (PEqualNP.TopForm.orN x1 x2 \ PEqualNP.TopForm.lam x1 x2).card := by
  intro G C S A U J cov hSz hL hTF hJ2 hSU hAJ hEq hDisj hCov hNe1 hLt hInt
  have hSpos : 0 < S.card := by omega
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp hSpos
  obtain ⟨gA, hgA, _⟩ := hCov e0 he0
  have hAne : A.Nonempty := ⟨gA, hgA⟩
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr hAne
  have hS3 : 3 ≤ S.card := by omega
  by_cases hIdle : ∃ g0 ∈ A, cov g0 = ∅
  · obtain ⟨g0, hg0, hEmpty⟩ := hIdle
    have hCov' : ∀ e ∈ S, ∃ g ∈ A.erase g0, e ∈ cov g := by
      intro e he
      obtain ⟨g, hg, heg⟩ := hCov e he
      have hne : g ≠ g0 := by
        intro hEqg
        rw [hEqg, hEmpty] at heg
        exact Finset.notMem_empty e heg
      exact ⟨g, Finset.mem_erase.mpr ⟨hne, hg⟩, heg⟩
    obtain ⟨g1, hg1, _⟩ := hCov' e0 he0
    have hA2 : 2 ≤ A.card := by
      have hne1 : g1 ≠ g0 := (Finset.mem_erase.mp hg1).1
      have hmem1 : g1 ∈ A := (Finset.mem_erase.mp hg1).2
      have hsub : ({g0, g1} : Finset ℕ) ⊆ A := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact hg0
        · rw [Finset.mem_singleton.mp hx1]; exact hmem1
      have hc : ({g0, g1} : Finset ℕ).card = 2 := Finset.card_pair hne1.symm
      exact hc ▸ Finset.card_le_card hsub
    have hS4 : 4 ≤ S.card := by omega
    exact hHasIdle C S A g0 hSz hL hTF hJ2 hSU hAJ hEq ⟨hg0, hEmpty, hA2, hS4, hLt⟩ hDisj hCov' hNe1 hInt
  · have hAct : ∀ g ∈ A, 2 ≤ (cov g).card := by
      intro g hg
      have hne0 : (cov g).card ≠ 0 := by
        intro h0
        exact hIdle ⟨g, hg, Finset.card_eq_zero.mp h0⟩
      have hne1 := hNe1 g hg
      omega
    exact hAllActive C S A hSz hL hTF hJ2 hSU hAJ hEq hDisj hCov hAct ⟨hAne, hS3, hLt⟩ hInt
