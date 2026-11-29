import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17231_2
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.size ≤ (27 : ℕ) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (15 : ℕ) ≤ x1.output ∧ x1.output < (14 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isAnd x1 (x1.output - (14 : ℕ)) →
        (∀ x4 < x1.size, PEqualNP.TopForm.opnd x1 x4 (0 : Fin (2 : ℕ)) ≠ PEqualNP.TopForm.opnd x1 x4 (1 : Fin (2 : ℕ))) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (0 : ℕ)).op = PEqualNP.CircuitLowerBounds.GateOp.or →
        Min.min (PEqualNP.TopForm.opnd x1 (0 : ℕ) (0 : Fin (2 : ℕ))) (PEqualNP.TopForm.opnd x1 (0 : ℕ) (1 : Fin (2 : ℕ))) = (0 : ℕ) →
        Max.max (PEqualNP.TopForm.opnd x1 (0 : ℕ) (0 : Fin (2 : ℕ))) (PEqualNP.TopForm.opnd x1 (0 : ℕ) (1 : Fin (2 : ℕ))) = (7 : ℕ) →
        (∀ (x8 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x8) = Bool.true ↔ ∃ (x9 : Fin (7 : ℕ)) (x10 : Fin (7 : ℕ)), (x9 = x10 ∨ x9 = x10 + (1 : Fin (7 : ℕ)) ∨ x9 = x10 + (3 : Fin (7 : ℕ))) ∧ x8 (Fin.castAdd (7 : ℕ) x9) = Bool.true ∧ x8 (Fin.natAdd (7 : ℕ) x10) = Bool.true) →
        ∃ (x9 : Bool), PEqualNP.ReadK.lineSingle x1 (14 : ℕ) (fun (x10 : ℕ) => x10 == if x9 = Bool.true then (7 : ℕ) else (0 : ℕ)) (0 : ℕ) (7 : ℕ) = Bool.true)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.size ≤ (27 : ℕ) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (15 : ℕ) ≤ x1.output ∧ x1.output < (14 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isOr x1 (x1.output - (14 : ℕ)) →
        (∀ x4 < x1.size, PEqualNP.TopForm.opnd x1 x4 (0 : Fin (2 : ℕ)) ≠ PEqualNP.TopForm.opnd x1 x4 (1 : Fin (2 : ℕ))) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (0 : ℕ)).op = PEqualNP.CircuitLowerBounds.GateOp.or →
        Min.min (PEqualNP.TopForm.opnd x1 (0 : ℕ) (0 : Fin (2 : ℕ))) (PEqualNP.TopForm.opnd x1 (0 : ℕ) (1 : Fin (2 : ℕ))) = (0 : ℕ) →
        Max.max (PEqualNP.TopForm.opnd x1 (0 : ℕ) (0 : Fin (2 : ℕ))) (PEqualNP.TopForm.opnd x1 (0 : ℕ) (1 : Fin (2 : ℕ))) = (7 : ℕ) →
        (∀ (x8 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x8) = Bool.true ↔ ∃ (x9 : Fin (7 : ℕ)) (x10 : Fin (7 : ℕ)), (x9 = x10 ∨ x9 = x10 + (1 : Fin (7 : ℕ)) ∨ x9 = x10 + (3 : Fin (7 : ℕ))) ∧ x8 (Fin.castAdd (7 : ℕ) x9) = Bool.true ∧ x8 (Fin.natAdd (7 : ℕ) x10) = Bool.true) →
        ∃ (x9 : Bool), PEqualNP.ReadK.lineSingle x1 (14 : ℕ) (fun (x10 : ℕ) => x10 == if x9 = Bool.true then (7 : ℕ) else (0 : ℕ)) (0 : ℕ) (7 : ℕ) = Bool.true) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), x1.size ≤ (27 : ℕ) → PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 → (∀ x4 < x1.size, PEqualNP.TopForm.opnd x1 x4 (0 : Fin (2 : ℕ)) ≠ PEqualNP.TopForm.opnd x1 x4 (1 : Fin (2 : ℕ))) → (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (0 : ℕ)).op = PEqualNP.CircuitLowerBounds.GateOp.or → Min.min (PEqualNP.TopForm.opnd x1 (0 : ℕ) (0 : Fin (2 : ℕ))) (PEqualNP.TopForm.opnd x1 (0 : ℕ) (1 : Fin (2 : ℕ))) = (0 : ℕ) → Max.max (PEqualNP.TopForm.opnd x1 (0 : ℕ) (0 : Fin (2 : ℕ))) (PEqualNP.TopForm.opnd x1 (0 : ℕ) (1 : Fin (2 : ℕ))) = (7 : ℕ) → (∀ (x8 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x8) = Bool.true ↔ ∃ (x9 : Fin (7 : ℕ)) (x10 : Fin (7 : ℕ)), (x9 = x10 ∨ x9 = x10 + (1 : Fin (7 : ℕ)) ∨ x9 = x10 + (3 : Fin (7 : ℕ))) ∧ x8 (Fin.castAdd (7 : ℕ) x9) = Bool.true ∧ x8 (Fin.natAdd (7 : ℕ) x10) = Bool.true) → ∃ (x9 : Bool), PEqualNP.ReadK.lineSingle x1 (14 : ℕ) (fun (x10 : ℕ) => x10 == if x9 = Bool.true then (7 : ℕ) else (0 : ℕ)) (0 : ℕ) (7 : ℕ) = Bool.true := by
  intro C hSz hAO2 hNe hG0Or hMin hMax hSpec
  let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
    fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]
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
  have hTrue : C.eval (List.ofFn (fun (_ : Fin (14 : ℕ)) => true)) = true :=
    (hSpec (fun _ => true)).mpr ⟨(0 : Fin (7 : ℕ)), (0 : Fin (7 : ℕ)), Or.inl rfl, rfl, rfl⟩
  have hOutLt : C.output < (14 : ℕ) + C.size := by
    by_contra hge
    have hge : (14 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (List.ofFn (fun (_ : Fin (14 : ℕ)) => true))).getD C.output false = true := hTrue
    have hl : (C.gates.foldl step (List.ofFn (fun (_ : Fin (14 : ℕ)) => true))).length = (14 : ℕ) + C.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (C.gates.foldl step (List.ofFn (fun (_ : Fin (14 : ℕ)) => true))).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hSingleFalse : ∀ (w0 : Fin (14 : ℕ)), C.eval (List.ofFn (fun i : Fin (14 : ℕ) => decide (i = w0))) = false := by
    intro w0
    cases h : C.eval (List.ofFn (fun i : Fin (14 : ℕ) => decide (i = w0)))
    · rfl
    · rcases (hSpec (fun i => decide (i = w0))).mp h with ⟨p, l, _, hp, hl⟩
      have hpw : Fin.castAdd (7 : ℕ) p = w0 := of_decide_eq_true hp
      have hlw : Fin.natAdd (7 : ℕ) l = w0 := of_decide_eq_true hl
      have hval : (↑(Fin.castAdd (7 : ℕ) p) : ℕ) = (↑(Fin.natAdd (7 : ℕ) l) : ℕ) :=
        congrArg Fin.val (hpw.trans hlw.symm)
      have hpl : (↑p : ℕ) = (7 : ℕ) + (↑l : ℕ) := hval
      omega
  have hOutGe14 : (14 : ℕ) ≤ C.output := by
    by_contra hlt
    have hlt : C.output < (14 : ℕ) := Nat.lt_of_not_ge hlt
    let w0 : Fin (14 : ℕ) := ⟨C.output, hlt⟩
    have hev : (C.gates.foldl step (List.ofFn (fun i : Fin (14 : ℕ) => decide (i = w0)))).getD C.output false = false :=
      hSingleFalse w0
    rw [hPref C.gates _ C.output (by rw [List.length_ofFn]; exact hlt)] at hev
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
    simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
    change decide (w0 = w0) = false at hev
    rw [decide_eq_true rfl] at hev
    exact Bool.noConfusion hev
  have hOutNe14 : C.output ≠ (14 : ℕ) := by
    intro h14
    have hPos : (0 : ℕ) < C.gates.length := by
      change C.output < (14 : ℕ) + C.gates.length at hOutLt
      omega
    let g0 : PEqualNP.CircuitLowerBounds.Gate := C.gates[(0 : ℕ)]'hPos
    have hg0Eq : PEqualNP.MetaComplexity.NestedCover.gateAt C (0 : ℕ) = g0 :=
      List.getD_eq_getElem _ _ hPos
    have hg0Len : g0.inputs.length = (2 : ℕ) := hAO2.2.2 g0 (List.getElem_mem hPos)
    have h0Mem : (0 : ℕ) ∈ g0.inputs := by
      have hOrMin : PEqualNP.TopForm.opnd C (0 : ℕ) (0 : Fin (2 : ℕ)) = (0 : ℕ) ∨
          PEqualNP.TopForm.opnd C (0 : ℕ) (1 : Fin (2 : ℕ)) = (0 : ℕ) := by
        have hm := hMin
        omega
      rcases hOrMin with h0 | h1
      · have hi0 : (0 : ℕ) < g0.inputs.length := by omega
        have heq : g0.inputs[(0 : ℕ)]'hi0 = (0 : ℕ) := by
          have h0' : (PEqualNP.MetaComplexity.NestedCover.gateAt C (0 : ℕ)).inputs.getD (0 : ℕ) (0 : ℕ) = (0 : ℕ) := h0
          rw [hg0Eq, List.getD_eq_getElem g0.inputs (0 : ℕ) hi0] at h0'
          exact h0'
        rw [← heq]
        exact List.getElem_mem hi0
      · have hi1 : (1 : ℕ) < g0.inputs.length := by omega
        have heq : g0.inputs[(1 : ℕ)]'hi1 = (0 : ℕ) := by
          have h1' : (PEqualNP.MetaComplexity.NestedCover.gateAt C (0 : ℕ)).inputs.getD (1 : ℕ) (0 : ℕ) = (0 : ℕ) := h1
          rw [hg0Eq, List.getD_eq_getElem g0.inputs (0 : ℕ) hi1] at h1'
          exact h1'
        rw [← heq]
        exact List.getElem_mem hi1
    let f0 : Fin (14 : ℕ) → Bool := fun i => decide (i = (0 : Fin (14 : ℕ)))
    have hF : (C.gates.foldl step (List.ofFn f0)).getD (14 : ℕ) false = false := by
      have h0 := hSingleFalse (0 : Fin (14 : ℕ))
      change (C.gates.foldl step (List.ofFn f0)).getD C.output false = false at h0
      rw [h14] at h0
      exact h0
    have hCons : C.gates = g0 :: C.gates.drop (1 : ℕ) := by
      have h := List.drop_eq_getElem_cons hPos
      rw [List.drop_zero] at h
      exact h
    rw [hCons, List.foldl_cons] at hF
    have hStepLen : (step (List.ofFn f0) g0).length = (15 : ℕ) := by
      dsimp only [step]
      rw [List.length_append, List.length_ofFn, List.length_singleton]
    rw [hPref (C.gates.drop (1 : ℕ)) (step (List.ofFn f0) g0) (14 : ℕ) (by rw [hStepLen]; omega)] at hF
    dsimp only [step] at hF
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]), List.length_ofFn, Nat.sub_self] at hF
    change g0.op.eval (g0.inputs.map fun i => (List.ofFn f0).getD i false) = false at hF
    have hg0op : g0.op = PEqualNP.CircuitLowerBounds.GateOp.or := by rw [← hg0Eq]; exact hG0Or
    rw [hg0op] at hF
    change (g0.inputs.map fun i => (List.ofFn f0).getD i false).any id = false at hF
    have h0Bit : (List.ofFn f0).getD (0 : ℕ) false = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      decide
    have hAnyTrue : (g0.inputs.map fun i => (List.ofFn f0).getD i false).any id = true :=
      List.any_eq_true.mpr ⟨true, List.mem_map.mpr ⟨(0 : ℕ), h0Mem, h0Bit⟩, rfl⟩
    rw [hAnyTrue] at hF
    exact Bool.noConfusion hF
  have hOutGe15 : (15 : ℕ) ≤ C.output := by omega
  have hkLt : C.output - (14 : ℕ) < C.gates.length := by
    change C.output < (14 : ℕ) + C.gates.length at hOutLt
    omega
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (14 : ℕ)) = C.gates[C.output - (14 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  rcases hAO2.1 (C.gates[C.output - (14 : ℕ)]'hkLt) (List.getElem_mem hkLt) with hAnd | hOr
  · exact hOutAnd C hSz hAO2 ⟨hOutGe15, hOutLt⟩ ⟨hkLt, by rw [hga]; exact hAnd⟩ hNe hG0Or hMin hMax hSpec
  · exact hOutOr C hSz hAO2 ⟨hOutGe15, hOutLt⟩ ⟨hkLt, by rw [hga]; exact hOr⟩ hNe hG0Or hMin hMax hSpec
