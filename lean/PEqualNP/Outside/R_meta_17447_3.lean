import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17447_3
    (hSingleWire :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (26 : ℕ) ≤ w ∧ w < (26 : ℕ) + x1.size →
        (∀ (x5 x6 : Finset (Fin (13 : ℕ))), (x1.wires (List.ofFn fun (x8 : Fin (26 : ℕ)) => if ↑x8 < (13 : ℕ) then Decidable.decide (Fin.ofNat (13 : ℕ) ↑x8 ∈ x5) else Decidable.decide (Fin.ofNat (13 : ℕ) ↑x8 ∈ x6))).getD w Bool.false = Bool.true ↔ ∃ x7 ∈ x5, ∃ x8 ∈ x6, (↑x7 + ↑x8) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (63 : ℕ) ≤ x1.size)
    (hTwoWires :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (w1 w2 : ℕ),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (26 : ℕ) ≤ w1 ∧ w1 < w2 ∧ w2 < (26 : ℕ) + x1.size →
        (∀ (x5 x6 : Finset (Fin (13 : ℕ))), ((x1.wires (List.ofFn fun (x8 : Fin (26 : ℕ)) => if ↑x8 < (13 : ℕ) then Decidable.decide (Fin.ofNat (13 : ℕ) ↑x8 ∈ x5) else Decidable.decide (Fin.ofNat (13 : ℕ) ↑x8 ∈ x6))).getD w1 Bool.false || (x1.wires (List.ofFn fun (x8 : Fin (26 : ℕ)) => if ↑x8 < (13 : ℕ) then Decidable.decide (Fin.ofNat (13 : ℕ) ↑x8 ∈ x5) else Decidable.decide (Fin.ofNat (13 : ℕ) ↑x8 ∈ x6))).getD w2 Bool.false) = Bool.true ↔ ∃ x7 ∈ x5, ∃ x8 ∈ x6, (↑x7 + ↑x8) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (63 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : List ℕ), PEqualNP.MetaComplexity.Monotone2 x1 → x2.length ≤ (2 : ℕ) → (∀ (x5 x6 : Finset (Fin (13 : ℕ))), PEqualNP.CircuitLowerBounds.GateOp.or.eval (List.map (fun (x7 : ℕ) => (x1.wires (List.ofFn fun (x8 : Fin (26 : ℕ)) => if ↑x8 < (13 : ℕ) then Decidable.decide (Fin.ofNat (13 : ℕ) ↑x8 ∈ x5) else Decidable.decide (Fin.ofNat (13 : ℕ) ↑x8 ∈ x6))).getD x7 Bool.false) x2) = Bool.true ↔ ∃ x7 ∈ x5, ∃ x8 ∈ x6, (↑x7 + ↑x8) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) → (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and → (63 : ℕ) ≤ x1.size := by
  intro C ws hMono hLenLe hSpec hLast
  let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
    fun s g => s ++ [g.op.eval (g.inputs.map fun i => s.getD i false)]
  have hLen : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool),
      (gs.foldl step s).length = s.length + gs.length := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s; simp
    | append_singleton gs g ih =>
      intro s
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, step, List.length_append, List.length_singleton]
      rw [ih s]
      omega
  have hPref : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool) (i : ℕ),
      i < s.length → (gs.foldl step s).getD i false = s.getD i false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s i _; rfl
    | append_singleton gs g ih =>
      intro s i hi
      have hl : (gs.foldl step s).length = s.length + gs.length := hLen gs s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((gs.foldl step s) ++ [_]).getD i false = s.getD i false
      rw [List.getD_append _ _ _ _ (by omega)]
      exact ih s i hi
  let mkIn : Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → List Bool :=
    fun x5 x6 => List.ofFn fun (x8 : Fin (26 : ℕ)) =>
      if ↑x8 < (13 : ℕ) then Decidable.decide (Fin.ofNat (13 : ℕ) ↑x8 ∈ x5)
      else Decidable.decide (Fin.ofNat (13 : ℕ) ↑x8 ∈ x6)
  have h00 : ∃ x7 ∈ ({(0 : Fin (13 : ℕ))} : Finset (Fin (13 : ℕ))), ∃ x8 ∈ ({(0 : Fin (13 : ℕ))} : Finset (Fin (13 : ℕ))), (↑x7 + ↑x8) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)] :=
    ⟨(0 : Fin (13 : ℕ)), Finset.mem_singleton_self _, (0 : Fin (13 : ℕ)), Finset.mem_singleton_self _, by decide⟩
  have hWiresLen : ∀ (x5 x6 : Finset (Fin (13 : ℕ))), (C.wires (mkIn x5 x6)).length = (26 : ℕ) + C.size := by
    intro x5 x6
    change (C.gates.foldl step (mkIn x5 x6)).length = (26 : ℕ) + C.gates.length
    rw [hLen]
    dsimp only [mkIn]
    rw [List.length_ofFn]
  have hNoRaw : ∀ w ∈ ws, (26 : ℕ) ≤ w := by
    intro w hw
    by_contra hlt
    have hlt : w < (26 : ℕ) := Nat.lt_of_not_ge hlt
    rcases Nat.lt_or_ge w (13 : ℕ) with hlo | hhi
    · let p0 : Fin (13 : ℕ) := ⟨w, hlo⟩
      have hValW : (C.wires (mkIn {p0} ∅)).getD w false = true := by
        change (C.gates.foldl step (mkIn {p0} ∅)).getD w false = true
        rw [hPref C.gates (mkIn {p0} ∅) w (by dsimp only [mkIn]; rw [List.length_ofFn]; exact hlt)]
        dsimp only [mkIn]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp only [hlt, ↓reduceDIte, Option.getD_some]
        change (if w < (13 : ℕ) then Decidable.decide (Fin.ofNat (13 : ℕ) w ∈ ({p0} : Finset (Fin (13 : ℕ)))) else Decidable.decide (Fin.ofNat (13 : ℕ) w ∈ (∅ : Finset (Fin (13 : ℕ))))) = true
        rw [if_pos hlo]
        have hfin : Fin.ofNat (13 : ℕ) w = p0 := Fin.ext (by show w % (13 : ℕ) = w; omega)
        rw [hfin]
        exact decide_eq_true (Finset.mem_singleton_self p0)
      have hOrTrue : PEqualNP.CircuitLowerBounds.GateOp.or.eval (ws.map fun x7 => (C.wires (mkIn {p0} ∅)).getD x7 false) = true := by
        change (ws.map fun x7 => (C.wires (mkIn {p0} ∅)).getD x7 false).any id = true
        exact List.any_eq_true.mpr ⟨true, List.mem_map.mpr ⟨w, hw, hValW⟩, rfl⟩
      rcases (hSpec {p0} ∅).mp hOrTrue with ⟨_, _, x8, hx8, _⟩
      exact Finset.notMem_empty x8 hx8
    · let l0 : Fin (13 : ℕ) := ⟨w - (13 : ℕ), by omega⟩
      have hValW : (C.wires (mkIn ∅ {l0})).getD w false = true := by
        change (C.gates.foldl step (mkIn ∅ {l0})).getD w false = true
        rw [hPref C.gates (mkIn ∅ {l0}) w (by dsimp only [mkIn]; rw [List.length_ofFn]; exact hlt)]
        dsimp only [mkIn]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp only [hlt, ↓reduceDIte, Option.getD_some]
        change (if w < (13 : ℕ) then Decidable.decide (Fin.ofNat (13 : ℕ) w ∈ (∅ : Finset (Fin (13 : ℕ)))) else Decidable.decide (Fin.ofNat (13 : ℕ) w ∈ ({l0} : Finset (Fin (13 : ℕ))))) = true
        rw [if_neg (by omega)]
        have hfin : Fin.ofNat (13 : ℕ) w = l0 := Fin.ext (by show w % (13 : ℕ) = w - (13 : ℕ); omega)
        rw [hfin]
        exact decide_eq_true (Finset.mem_singleton_self l0)
      have hOrTrue : PEqualNP.CircuitLowerBounds.GateOp.or.eval (ws.map fun x7 => (C.wires (mkIn ∅ {l0})).getD x7 false) = true := by
        change (ws.map fun x7 => (C.wires (mkIn ∅ {l0})).getD x7 false).any id = true
        exact List.any_eq_true.mpr ⟨true, List.mem_map.mpr ⟨w, hw, hValW⟩, rfl⟩
      rcases (hSpec ∅ {l0}).mp hOrTrue with ⟨x7, hx7, _⟩
      exact Finset.notMem_empty x7 hx7
  have hNe0 : ws.length ≠ (0 : ℕ) := by
    intro h0
    have hNil : ws = [] := List.eq_nil_of_length_eq_zero h0
    have hT := (hSpec {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}).mpr h00
    rw [hNil] at hT
    change false = true at hT
    exact Bool.noConfusion hT
  have hSingleLt : ∀ (w : ℕ),
      (∀ (x5 x6 : Finset (Fin (13 : ℕ))), (C.wires (mkIn x5 x6)).getD w false = true ↔ ∃ x7 ∈ x5, ∃ x8 ∈ x6, (↑x7 + ↑x8) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]) →
      w < (26 : ℕ) + C.size := by
    intro w hwSpec
    by_contra hge
    have hge : (26 : ℕ) + C.size ≤ w := Nat.le_of_not_lt hge
    have hT := (hwSpec {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}).mpr h00
    rw [List.getD_eq_default _ _ (by rw [hWiresLen]; exact hge)] at hT
    exact Bool.noConfusion hT
  by_cases hLen1 : ws.length = (1 : ℕ)
  · have hPos : (0 : ℕ) < ws.length := by omega
    let w : ℕ := ws[(0 : ℕ)]'hPos
    have hEq1 : ws = [w] := by
      apply List.ext_getElem
      · rw [hLen1]; rfl
      · intro i hi1 _
        have hi0 : i = (0 : ℕ) := by omega
        subst hi0
        rfl
    have hwGe : (26 : ℕ) ≤ w := hNoRaw w (List.getElem_mem hPos)
    have hwSpec : ∀ (x5 x6 : Finset (Fin (13 : ℕ))), (C.wires (mkIn x5 x6)).getD w false = true ↔ ∃ x7 ∈ x5, ∃ x8 ∈ x6, (↑x7 + ↑x8) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)] := by
      intro x5 x6
      have h := hSpec x5 x6
      rw [hEq1] at h
      change (((C.wires (mkIn x5 x6)).getD w false || false) = true) ↔ _ at h
      rw [Bool.or_false] at h
      exact h
    exact hSingleWire C w hMono ⟨hwGe, hSingleLt w hwSpec⟩ hwSpec hLast
  · have hLen2 : ws.length = (2 : ℕ) := by omega
    have hPos0 : (0 : ℕ) < ws.length := by omega
    have hPos1 : (1 : ℕ) < ws.length := by omega
    let a : ℕ := ws[(0 : ℕ)]'hPos0
    let b : ℕ := ws[(1 : ℕ)]'hPos1
    have hEq2 : ws = [a, b] := by
      apply List.ext_getElem
      · rw [hLen2]; rfl
      · intro i hi1 _
        by_cases hi0 : i = (0 : ℕ)
        · subst hi0; rfl
        · have hi1eq : i = (1 : ℕ) := by omega
          subst hi1eq; rfl
    have haGe : (26 : ℕ) ≤ a := hNoRaw a (List.getElem_mem hPos0)
    have hbGe : (26 : ℕ) ≤ b := hNoRaw b (List.getElem_mem hPos1)
    have habSpec : ∀ (x5 x6 : Finset (Fin (13 : ℕ))), ((C.wires (mkIn x5 x6)).getD a false || (C.wires (mkIn x5 x6)).getD b false) = true ↔ ∃ x7 ∈ x5, ∃ x8 ∈ x6, (↑x7 + ↑x8) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)] := by
      intro x5 x6
      have h := hSpec x5 x6
      rw [hEq2] at h
      change (((C.wires (mkIn x5 x6)).getD a false || ((C.wires (mkIn x5 x6)).getD b false || false)) = true) ↔ _ at h
      rw [Bool.or_false] at h
      exact h
    by_cases haLt : a < (26 : ℕ) + C.size
    · by_cases hbLt : b < (26 : ℕ) + C.size
      · by_cases habEq : a = b
        · have haSpec : ∀ (x5 x6 : Finset (Fin (13 : ℕ))), (C.wires (mkIn x5 x6)).getD a false = true ↔ ∃ x7 ∈ x5, ∃ x8 ∈ x6, (↑x7 + ↑x8) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)] := by
            intro x5 x6
            have h := habSpec x5 x6
            rw [habEq, Bool.or_self] at h
            rw [habEq]
            exact h
          exact hSingleWire C a hMono ⟨haGe, haLt⟩ haSpec hLast
        · rcases lt_or_gt_of_ne habEq with hlt | hgt
          · exact hTwoWires C a b hMono ⟨haGe, hlt, hbLt⟩ habSpec hLast
          · refine hTwoWires C b a hMono ⟨hbGe, hgt, haLt⟩ ?_ hLast
            intro x5 x6
            rw [Bool.or_comm]
            exact habSpec x5 x6
      · have hbGeSz : (26 : ℕ) + C.size ≤ b := Nat.le_of_not_lt hbLt
        have haSpec : ∀ (x5 x6 : Finset (Fin (13 : ℕ))), (C.wires (mkIn x5 x6)).getD a false = true ↔ ∃ x7 ∈ x5, ∃ x8 ∈ x6, (↑x7 + ↑x8) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)] := by
          intro x5 x6
          have h := habSpec x5 x6
          have hbF : (C.wires (mkIn x5 x6)).getD b false = false :=
            List.getD_eq_default _ _ (by rw [hWiresLen]; exact hbGeSz)
          rw [hbF, Bool.or_false] at h
          exact h
        exact hSingleWire C a hMono ⟨haGe, haLt⟩ haSpec hLast
    · have haGeSz : (26 : ℕ) + C.size ≤ a := Nat.le_of_not_lt haLt
      have hbSpec : ∀ (x5 x6 : Finset (Fin (13 : ℕ))), (C.wires (mkIn x5 x6)).getD b false = true ↔ ∃ x7 ∈ x5, ∃ x8 ∈ x6, (↑x7 + ↑x8) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)] := by
        intro x5 x6
        have h := habSpec x5 x6
        rw [List.getD_eq_default _ _ (by rw [hWiresLen]; exact haGeSz), Bool.false_or] at h
        exact h
      exact hSingleWire C b hMono ⟨hbGe, hSingleLt b hbSpec⟩ hbSpec hLast
