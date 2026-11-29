import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17840_1
    (hDirect :
      ∀ (x1 : SimpleGraph (Fin (26 : ℕ))) [DecidableRel x1.Adj] (x3 : PEqualNP.CircuitLowerBounds.Circuit),
        (x1 = SimpleGraph.fromRel fun (x4 x5 : Fin (26 : ℕ)) => ↑x4 < (13 : ℕ) ∧ (13 : ℕ) ≤ ↑x5 ∧ (↑x4 + (26 : ℕ) - ↑x5) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) →
        PEqualNP.TopForm.IsLeastAO x1 x3 →
        PEqualNP.TopForm.TopForm x1 x3 →
        x3.size ≤ (64 : ℕ) →
        ∀ x8 < x3.size,
          (∀ x10 < x8, (fun (x12 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x12).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ x14 ∈ PEqualNP.TopForm.side x3 x12 (0 : Fin (2 : ℕ)), ∀ x16 ∈ PEqualNP.TopForm.side x3 x12 (1 : Fin (2 : ℕ)), x1.Adj x14 x16) x10) →
          (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x8).op = PEqualNP.CircuitLowerBounds.GateOp.and →
          ∀ (x12 : Fin (2 : ℕ)) (x13 : Fin (26 : ℕ)),
            PEqualNP.TopForm.side x3 x8 x12 = {x13} →
            ∀ x15 ∈ PEqualNP.TopForm.side x3 x8 ((1 : Fin (2 : ℕ)) - x12),
              (↑x15 : ℕ) = PEqualNP.TopForm.opnd x3 x8 ((1 : Fin (2 : ℕ)) - x12) →
              x1.Adj x13 x15)
    (hViaOr :
      ∀ (x1 : SimpleGraph (Fin (26 : ℕ))) [DecidableRel x1.Adj] (x3 : PEqualNP.CircuitLowerBounds.Circuit),
        (x1 = SimpleGraph.fromRel fun (x4 x5 : Fin (26 : ℕ)) => ↑x4 < (13 : ℕ) ∧ (13 : ℕ) ≤ ↑x5 ∧ (↑x4 + (26 : ℕ) - ↑x5) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) →
        PEqualNP.TopForm.IsLeastAO x1 x3 →
        PEqualNP.TopForm.TopForm x1 x3 →
        x3.size ≤ (64 : ℕ) →
        ∀ x8 < x3.size,
          (∀ x10 < x8, (fun (x12 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x12).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ x14 ∈ PEqualNP.TopForm.side x3 x12 (0 : Fin (2 : ℕ)), ∀ x16 ∈ PEqualNP.TopForm.side x3 x12 (1 : Fin (2 : ℕ)), x1.Adj x14 x16) x10) →
          (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x8).op = PEqualNP.CircuitLowerBounds.GateOp.and →
          ∀ (x12 : Fin (2 : ℕ)) (x13 : Fin (26 : ℕ)),
            PEqualNP.TopForm.side x3 x8 x12 = {x13} →
            ∀ x15 ∈ PEqualNP.TopForm.side x3 x8 ((1 : Fin (2 : ℕ)) - x12),
              ∀ (k : ℕ),
                k < x3.size →
                (26 : ℕ) ≤ PEqualNP.TopForm.opnd x3 x8 ((1 : Fin (2 : ℕ)) - x12) ∧ PEqualNP.TopForm.opnd x3 x8 ((1 : Fin (2 : ℕ)) - x12) < (26 : ℕ) + x8 →
                PEqualNP.CleanedNonEdge.OrReaches (26 : ℕ) x3 (PEqualNP.TopForm.opnd x3 x8 ((1 : Fin (2 : ℕ)) - x12)) k →
                (PEqualNP.MetaComplexity.NestedCover.gateAt x3 k).op = PEqualNP.CircuitLowerBounds.GateOp.or →
                (↑x15 : ℕ) ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x3 k).inputs →
                x1.Adj x13 x15) :
    ∀ (x1 : SimpleGraph (Fin (26 : ℕ))) [DecidableRel x1.Adj] (x3 : PEqualNP.CircuitLowerBounds.Circuit), (x1 = SimpleGraph.fromRel fun (x4 x5 : Fin (26 : ℕ)) => ↑x4 < (13 : ℕ) ∧ (13 : ℕ) ≤ ↑x5 ∧ (↑x4 + (26 : ℕ) - ↑x5) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) → PEqualNP.TopForm.IsLeastAO x1 x3 → PEqualNP.TopForm.TopForm x1 x3 → x3.size ≤ (64 : ℕ) → ∀ x8 < x3.size, (∀ x10 < x8, (fun (x12 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x12).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ x14 ∈ PEqualNP.TopForm.side x3 x12 (0 : Fin (2 : ℕ)), ∀ x16 ∈ PEqualNP.TopForm.side x3 x12 (1 : Fin (2 : ℕ)), x1.Adj x14 x16) x10) → (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x8).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ (x12 : Fin (2 : ℕ)) (x13 : Fin (26 : ℕ)), PEqualNP.TopForm.side x3 x8 x12 = {x13} → ∀ x15 ∈ PEqualNP.TopForm.side x3 x8 ((1 : Fin (2 : ℕ)) - x12), x1.Adj x13 x15 := by
  intro x1 x2 x3 hEq hLeast hTF hSz x8 hx8 hIH hAnd x12 x13 hSide13 x15 hSide15
  have hx8' : x8 < x3.gates.length := hx8
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt x3 x8 = x3.gates[x8]'hx8' :=
    List.getD_eq_getElem _ _ hx8'
  have hInLen : (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x8).inputs.length = (2 : ℕ) := by
    rw [hga]
    exact hLeast.1.2.2 (x3.gates[x8]'hx8') (List.getElem_mem hx8')
  have hIdxLt : (↑((1 : Fin (2 : ℕ)) - x12) : ℕ) < (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x8).inputs.length := by
    rw [hInLen]
    exact ((1 : Fin (2 : ℕ)) - x12).isLt
  have hOpndMem : PEqualNP.TopForm.opnd x3 x8 ((1 : Fin (2 : ℕ)) - x12) ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x8).inputs := by
    change (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x8).inputs.getD (↑((1 : Fin (2 : ℕ)) - x12)) (0 : ℕ) ∈ _
    rw [List.getD_eq_getElem _ _ hIdxLt]
    exact List.getElem_mem hIdxLt
  have hOpndLt : PEqualNP.TopForm.opnd x3 x8 ((1 : Fin (2 : ℕ)) - x12) < (26 : ℕ) + x8 :=
    hLeast.1.2.1 x8 hx8' _ hOpndMem
  have hMem : (↑x15 : ℕ) = PEqualNP.TopForm.opnd x3 x8 ((1 : Fin (2 : ℕ)) - x12) ∨
      ∃ k < x3.gates.length,
        PEqualNP.CleanedNonEdge.OrReaches (26 : ℕ) x3 (PEqualNP.TopForm.opnd x3 x8 ((1 : Fin (2 : ℕ)) - x12)) k ∧
        (PEqualNP.MetaComplexity.NestedCover.gateAt x3 k).op = PEqualNP.CircuitLowerBounds.GateOp.or ∧
        (↑x15 : ℕ) ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x3 k).inputs := by
    let _ : DecidableEq PEqualNP.CircuitLowerBounds.GateOp := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    exact (Finset.mem_filter.mp hSide15).2
  rcases hMem with hEqW | ⟨k, hkLt, hReach, hOrK, hInK⟩
  · exact @hDirect x1 x2 x3 hEq hLeast hTF hSz x8 hx8 hIH hAnd x12 x13 hSide13 x15 hSide15 hEqW
  · exact @hViaOr x1 x2 x3 hEq hLeast hTF hSz x8 hx8 hIH hAnd x12 x13 hSide13 x15 hSide15 k hkLt ⟨hReach.1, hOpndLt⟩ hReach hOrK hInK
