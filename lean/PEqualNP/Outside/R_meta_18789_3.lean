import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18789_3
    (hRawOther :
      let x1 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) [((0 : ℕ), (9 : ℕ)), ((0 : ℕ), (10 : ℕ)), ((1 : ℕ), (4 : ℕ)), ((1 : ℕ), (8 : ℕ)), ((2 : ℕ), (5 : ℕ)), ((2 : ℕ), (10 : ℕ)), ((3 : ℕ), (6 : ℕ)), ((3 : ℕ), (7 : ℕ)), ((4 : ℕ), (8 : ℕ)), ((4 : ℕ), (10 : ℕ)), ((5 : ℕ), (8 : ℕ)), ((5 : ℕ), (9 : ℕ)), ((6 : ℕ), (7 : ℕ)), ((6 : ℕ), (10 : ℕ)), ((7 : ℕ), (9 : ℕ)), ((8 : ℕ), (9 : ℕ))];
      ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit) (x8 v : Fin (11 : ℕ)) (x9 x10 u : ℕ),
        have ga : ℕ → PEqualNP.CircuitLowerBounds.Gate := PEqualNP.MetaComplexity.NestedCover.gateAt x2;
        PEqualNP.TopForm.IsLeastAO x1 x2 ∧ PEqualNP.TopForm.TopForm x1 x2 ∧ (2 : ℕ) ≤ (PEqualNP.TopForm.junk x1 x2).card ∧ x2.size ≤ (21 : ℕ) →
        (2 : ℕ) * (PEqualNP.TopForm.centreless x1 x2).card + (PEqualNP.TopForm.junk x1 x2).card + (PEqualNP.TopForm.orN x1 x2 \ PEqualNP.TopForm.lam x1 x2).card < (2 : ℕ) * (PEqualNP.TopForm.Ustar x1 x2).card →
        ↑x8 < (4 : ℕ) ∧ x9 < x10 ∧ x10 < x2.size ∧ u < (11 : ℕ) + x10 →
        (ga x9).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (ga x10).op = PEqualNP.CircuitLowerBounds.GateOp.or →
        ((ga x9).inputs = [↑x8, ↑v] ∨ (ga x9).inputs = [↑v, ↑x8]) →
        ((ga x10).inputs = [(11 : ℕ) + x9, u] ∨ (ga x10).inputs = [u, (11 : ℕ) + x9]) →
        (∀ x16 < x2.size, ↑x8 ∈ (ga x16).inputs ↔ x16 = x9) →
        (∀ x17 < x2.size, (11 : ℕ) + x9 ∈ (ga x17).inputs ↔ x17 = x10) →
        ∃ (x19 : Fin (11 : ℕ)) (x20 : PEqualNP.CircuitLowerBounds.Circuit), ↑x19 < (4 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (11 : ℕ) x20 ∧ x20.size ≤ (18 : ℕ) ∧ ∀ (x21 : Fin (11 : ℕ) → Bool), x21 x19 = Bool.false → PEqualNP.MetaComplexity.circuitFun (11 : ℕ) x20 x21 = PEqualNP.MetaComplexity.NestedCover.graphFun x1 ∅ x21)
    (hGateOther :
      let x1 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) [((0 : ℕ), (9 : ℕ)), ((0 : ℕ), (10 : ℕ)), ((1 : ℕ), (4 : ℕ)), ((1 : ℕ), (8 : ℕ)), ((2 : ℕ), (5 : ℕ)), ((2 : ℕ), (10 : ℕ)), ((3 : ℕ), (6 : ℕ)), ((3 : ℕ), (7 : ℕ)), ((4 : ℕ), (8 : ℕ)), ((4 : ℕ), (10 : ℕ)), ((5 : ℕ), (8 : ℕ)), ((5 : ℕ), (9 : ℕ)), ((6 : ℕ), (7 : ℕ)), ((6 : ℕ), (10 : ℕ)), ((7 : ℕ), (9 : ℕ)), ((8 : ℕ), (9 : ℕ))];
      ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit) (x8 : Fin (11 : ℕ)) (x9 x10 k u r : ℕ),
        have ga : ℕ → PEqualNP.CircuitLowerBounds.Gate := PEqualNP.MetaComplexity.NestedCover.gateAt x2;
        PEqualNP.TopForm.IsLeastAO x1 x2 ∧ PEqualNP.TopForm.TopForm x1 x2 ∧ (2 : ℕ) ≤ (PEqualNP.TopForm.junk x1 x2).card ∧ x2.size ≤ (21 : ℕ) →
        (2 : ℕ) * (PEqualNP.TopForm.centreless x1 x2).card + (PEqualNP.TopForm.junk x1 x2).card + (PEqualNP.TopForm.orN x1 x2 \ PEqualNP.TopForm.lam x1 x2).card < (2 : ℕ) * (PEqualNP.TopForm.Ustar x1 x2).card →
        ↑x8 < (4 : ℕ) ∧ k < x9 ∧ x9 < x10 ∧ x10 < x2.size ∧ r < x2.size ∧ r ≠ x9 ∧ u < (11 : ℕ) + x10 →
        (ga x9).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (ga x10).op = PEqualNP.CircuitLowerBounds.GateOp.or →
        ((ga x9).inputs = [↑x8, (11 : ℕ) + k] ∨ (ga x9).inputs = [(11 : ℕ) + k, ↑x8]) →
        (11 : ℕ) + k ∈ (ga r).inputs →
        ((ga x10).inputs = [(11 : ℕ) + x9, u] ∨ (ga x10).inputs = [u, (11 : ℕ) + x9]) →
        (∀ x16 < x2.size, ↑x8 ∈ (ga x16).inputs ↔ x16 = x9) →
        (∀ x17 < x2.size, (11 : ℕ) + x9 ∈ (ga x17).inputs ↔ x17 = x10) →
        ∃ (x19 : Fin (11 : ℕ)) (x20 : PEqualNP.CircuitLowerBounds.Circuit), ↑x19 < (4 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (11 : ℕ) x20 ∧ x20.size ≤ (18 : ℕ) ∧ ∀ (x21 : Fin (11 : ℕ) → Bool), x21 x19 = Bool.false → PEqualNP.MetaComplexity.circuitFun (11 : ℕ) x20 x21 = PEqualNP.MetaComplexity.NestedCover.graphFun x1 ∅ x21) :
    let x1 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) [((0 : ℕ), (9 : ℕ)), ((0 : ℕ), (10 : ℕ)), ((1 : ℕ), (4 : ℕ)), ((1 : ℕ), (8 : ℕ)), ((2 : ℕ), (5 : ℕ)), ((2 : ℕ), (10 : ℕ)), ((3 : ℕ), (6 : ℕ)), ((3 : ℕ), (7 : ℕ)), ((4 : ℕ), (8 : ℕ)), ((4 : ℕ), (10 : ℕ)), ((5 : ℕ), (8 : ℕ)), ((5 : ℕ), (9 : ℕ)), ((6 : ℕ), (7 : ℕ)), ((6 : ℕ), (10 : ℕ)), ((7 : ℕ), (9 : ℕ)), ((8 : ℕ), (9 : ℕ))]; ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsLeastAO x1 x2 → PEqualNP.TopForm.TopForm x1 x2 → (2 : ℕ) ≤ (PEqualNP.TopForm.junk x1 x2).card → x2.size ≤ (21 : ℕ) → (2 : ℕ) * (PEqualNP.TopForm.centreless x1 x2).card + (PEqualNP.TopForm.junk x1 x2).card + (PEqualNP.TopForm.orN x1 x2 \ PEqualNP.TopForm.lam x1 x2).card < (2 : ℕ) * (PEqualNP.TopForm.Ustar x1 x2).card → ∀ (x8 : Fin (11 : ℕ)) (x9 x10 : ℕ), ↑x8 < (4 : ℕ) → x9 < x10 → x10 < x2.size → (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9).op = PEqualNP.CircuitLowerBounds.GateOp.and → (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x10).op = PEqualNP.CircuitLowerBounds.GateOp.or → (∀ x16 < x2.size, ↑x8 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x16).inputs ↔ x16 = x9) → (∀ x17 < x2.size, (11 : ℕ) + x9 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x17).inputs ↔ x17 = x10) → (∀ (x18 : ℕ), (11 : ℕ) + x18 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9).inputs → ∃ x20 < x2.size, x20 ≠ x9 ∧ (11 : ℕ) + x18 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x20).inputs) → ∃ (x19 : Fin (11 : ℕ)) (x20 : PEqualNP.CircuitLowerBounds.Circuit), ↑x19 < (4 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (11 : ℕ) x20 ∧ x20.size ≤ (18 : ℕ) ∧ ∀ (x21 : Fin (11 : ℕ) → Bool), x21 x19 = Bool.false → PEqualNP.MetaComplexity.circuitFun (11 : ℕ) x20 x21 = PEqualNP.MetaComplexity.NestedCover.graphFun x1 ∅ x21 := by
  intro G C hLeast hTF hJ2 hSz hBnd v g h hv4 hgh hhSz hOpG hOpH hReadV hReadG hShared
  have hAO := hLeast.1
  have hgLt : g < C.gates.length := by change g < C.size; omega
  have hhLt : h < C.gates.length := by change h < C.size; omega
  have hgaG : PEqualNP.MetaComplexity.NestedCover.gateAt C g = C.gates[g]'hgLt := by
    change C.gates.getD g ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩ = _
    exact List.getD_eq_getElem _ _ hgLt
  have hgaH : PEqualNP.MetaComplexity.NestedCover.gateAt C h = C.gates[h]'hhLt := by
    change C.gates.getD h ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩ = _
    exact List.getD_eq_getElem _ _ hhLt
  have hLenG : (PEqualNP.MetaComplexity.NestedCover.gateAt C g).inputs.length = 2 := by
    rw [hgaG]
    exact hAO.2.2 (C.gates[g]'hgLt) (List.getElem_mem hgLt)
  have hLenH : (PEqualNP.MetaComplexity.NestedCover.gateAt C h).inputs.length = 2 := by
    rw [hgaH]
    exact hAO.2.2 (C.gates[h]'hhLt) (List.getElem_mem hhLt)
  have hPair : ∀ (l : List ℕ) (x : ℕ), l.length = 2 → x ∈ l → ∃ y, y ∈ l ∧ (l = [x, y] ∨ l = [y, x]) := by
    intro l x hl hx
    cases l with
    | nil => cases hl
    | cons a l1 =>
      cases l1 with
      | nil => cases hl
      | cons b l2 =>
        cases l2 with
        | nil =>
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, Or.inl rfl⟩
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact ⟨a, List.mem_cons_self, Or.inr rfl⟩
            · cases hx2
        | cons _ _ => cases hl
  have hvInG : (v : ℕ) ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C g).inputs :=
    (hReadV g (Nat.lt_trans hgh hhSz)).mpr rfl
  have hgInH : 11 + g ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C h).inputs :=
    (hReadG h hhSz).mpr rfl
  obtain ⟨w, hwMem, hwPair⟩ := hPair _ (v : ℕ) hLenG hvInG
  obtain ⟨u, huMem, huPair⟩ := hPair _ (11 + g) hLenH hgInH
  have hwLt : w < 11 + g := hAO.2.1 g hgLt w hwMem
  have huLt : u < 11 + h := hAO.2.1 h hhLt u huMem
  rcases Nat.lt_or_ge w 11 with hwRaw | hwGate
  · let v2 : Fin 11 := ⟨w, hwRaw⟩
    have hv2Eq : (v2 : ℕ) = w := rfl
    rw [← hv2Eq] at hwPair
    exact hRawOther C v v2 g h u ⟨hLeast, hTF, hJ2, hSz⟩ hBnd ⟨hv4, hgh, hhSz, huLt⟩ ⟨hOpG, hOpH⟩ hwPair huPair hReadV hReadG
  · let k : ℕ := w - 11
    have hkEq : 11 + k = w := by omega
    have hkLt : k < g := by omega
    rw [← hkEq] at hwMem hwPair
    obtain ⟨r, hrSz, hrNe, hkInR⟩ := hShared k hwMem
    exact hGateOther C v g h k u r ⟨hLeast, hTF, hJ2, hSz⟩ hBnd ⟨hv4, hkLt, hgh, hhSz, hrSz, hrNe, huLt⟩ ⟨hOpG, hOpH⟩ hwPair hkInR huPair hReadV hReadG
