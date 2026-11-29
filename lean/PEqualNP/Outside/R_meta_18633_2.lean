import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18633_2
    (hZeroOrN :
      ∀ (x1 : SimpleGraph (Fin (26 : ℕ))) [x2 : DecidableRel x1.Adj] (x3 : PEqualNP.CircuitLowerBounds.Circuit),
        (x1 = SimpleGraph.fromRel fun (x4 x5 : Fin (26 : ℕ)) => ↑x4 < (13 : ℕ) ∧ (13 : ℕ) ≤ ↑x5 ∧ (↑x4 + (26 : ℕ) - ↑x5) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) →
        PEqualNP.TopForm.IsLeastAO x1 x3 →
        PEqualNP.TopForm.TopForm x1 x3 →
        x3.size ≤ (64 : ℕ) →
        have x8 : Finset ℕ := PEqualNP.TopForm.tops x1 x3;
        have x9 : Finset ℕ := PEqualNP.TopForm.centreless x1 x3;
        have x10 : Finset ℕ := PEqualNP.TopForm.junk x1 x3;
        have x11 : Finset (Sym2 (Fin (26 : ℕ))) := PEqualNP.TopForm.Ustar x1 x3;
        PEqualNP.TopForm.orN x1 x3 \ PEqualNP.TopForm.lam x1 x3 = ∅ →
        (2 : ℕ) ≤ x9.card →
        (2 : ℕ) ≤ x10.card →
        (5 : ℕ) ≤ x11.card →
        (x8 \ x9).card + (2 : ℕ) * x9.card + x10.card ≤ (13 : ℕ) + x11.card →
        (8 : ℕ) * x9.card + (4 : ℕ) * x10.card ≤ (5 : ℕ) * x11.card →
        (52 : ℕ) ≤ (4 : ℕ) * (x8 \ x9).card + x11.card →
        (∀ (x18 : Finset (Fin (26 : ℕ))), PEqualNP.MetaComplexity.NestedCover.IsMinCover (x1.deleteEdges ↑x11) x18 → x18.card ≤ (x8 \ x9).card) →
        False)
    (hPosOrN :
      ∀ (x1 : SimpleGraph (Fin (26 : ℕ))) [x2 : DecidableRel x1.Adj] (x3 : PEqualNP.CircuitLowerBounds.Circuit),
        (x1 = SimpleGraph.fromRel fun (x4 x5 : Fin (26 : ℕ)) => ↑x4 < (13 : ℕ) ∧ (13 : ℕ) ≤ ↑x5 ∧ (↑x4 + (26 : ℕ) - ↑x5) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) →
        PEqualNP.TopForm.IsLeastAO x1 x3 →
        PEqualNP.TopForm.TopForm x1 x3 →
        x3.size ≤ (64 : ℕ) →
        have x8 : Finset ℕ := PEqualNP.TopForm.tops x1 x3;
        have x9 : Finset ℕ := PEqualNP.TopForm.centreless x1 x3;
        have x10 : Finset ℕ := PEqualNP.TopForm.junk x1 x3;
        have x11 : Finset (Sym2 (Fin (26 : ℕ))) := PEqualNP.TopForm.Ustar x1 x3;
        have x12 : Finset ℕ := PEqualNP.TopForm.orN x1 x3 \ PEqualNP.TopForm.lam x1 x3;
        x12.Nonempty →
        (2 : ℕ) ≤ x9.card →
        (2 : ℕ) ≤ x10.card →
        (6 : ℕ) ≤ x11.card →
        (x8 \ x9).card + (2 : ℕ) * x9.card + x10.card + x12.card ≤ (13 : ℕ) + x11.card →
        (8 : ℕ) * x9.card + (4 : ℕ) * x10.card + (4 : ℕ) * x12.card ≤ (5 : ℕ) * x11.card →
        (52 : ℕ) ≤ (4 : ℕ) * (x8 \ x9).card + x11.card →
        (∀ (x18 : Finset (Fin (26 : ℕ))), PEqualNP.MetaComplexity.NestedCover.IsMinCover (x1.deleteEdges ↑x11) x18 → x18.card ≤ (x8 \ x9).card) →
        False) :
    ∀ (x1 : SimpleGraph (Fin (26 : ℕ))) [x2 : DecidableRel x1.Adj] (x3 : PEqualNP.CircuitLowerBounds.Circuit),   (x1 = SimpleGraph.fromRel fun (x4 x5 : Fin (26 : ℕ)) => ↑x4 < (13 : ℕ) ∧ (13 : ℕ) ≤ ↑x5 ∧ (↑x4 + (26 : ℕ) - ↑x5) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) →     PEqualNP.TopForm.IsLeastAO x1 x3 →       PEqualNP.TopForm.TopForm x1 x3 →         x3.size ≤ (64 : ℕ) →           have x8 : Finset ℕ := PEqualNP.TopForm.tops x1 x3;           have x9 : Finset ℕ := PEqualNP.TopForm.centreless x1 x3;           have x10 : Finset ℕ := PEqualNP.TopForm.junk x1 x3;           have x11 : Finset (Sym2 (Fin (26 : ℕ))) := PEqualNP.TopForm.Ustar x1 x3;           have x12 : Finset ℕ := PEqualNP.TopForm.orN x1 x3 \ PEqualNP.TopForm.lam x1 x3;           (2 : ℕ) ≤ x9.card → (2 : ℕ) ≤ x10.card → (4 : ℕ) ≤ x11.card → (x8 \ x9).card + (2 : ℕ) * x9.card + x10.card + x12.card ≤ (13 : ℕ) + x11.card → (52 : ℕ) ≤ (4 : ℕ) * (x8 \ x9).card + x11.card → (∀ (x18 : Finset (Fin (26 : ℕ))), PEqualNP.MetaComplexity.NestedCover.IsMinCover (x1.deleteEdges ↑x11) x18 → x18.card ≤ (x8 \ x9).card) → False := by
  intro G _ C hG hLeast hTF hSz t c j u m hc2 hj2 hu4 hBud h52 hCov
  have hLinear : 8 * c.card + 4 * j.card + 4 * m.card ≤ 5 * u.card := by omega
  by_cases hm : m = ∅
  · have hm0 : m.card = 0 := by rw [hm]; exact Finset.card_empty
    have hu5 : 5 ≤ u.card := by omega
    have hBud0 : (t \ c).card + 2 * c.card + j.card ≤ 13 + u.card := by omega
    have hLin0 : 8 * c.card + 4 * j.card ≤ 5 * u.card := by omega
    exact @hZeroOrN G _ C hG hLeast hTF hSz hm hc2 hj2 hu5 hBud0 hLin0 h52 hCov
  · have hmNE : m.Nonempty := Finset.nonempty_iff_ne_empty.mpr hm
    have hm1 : 1 ≤ m.card := Finset.card_pos.mpr hmNE
    have hu6 : 6 ≤ u.card := by omega
    exact @hPosOrN G _ C hG hLeast hTF hSz hmNE hc2 hj2 hu6 hBud hLinear h52 hCov
