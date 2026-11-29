import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_7923_3
    (hOutAnd :
      have x1 : List ℕ := [(15 : ℕ), (29 : ℕ), (43 : ℕ), (57 : ℕ), (71 : ℕ), (85 : ℕ), (99 : ℕ), (113 : ℕ), (135 : ℕ), (149 : ℕ), (163 : ℕ), (177 : ℕ), (269 : ℕ), (325 : ℕ), (389 : ℕ), (526 : ℕ), (540 : ℕ), (582 : ℕ), (596 : ℕ), (1066 : ℕ), (1186 : ℕ), (1288 : ℕ), (1408 : ℕ), (1546 : ℕ)];
      have x2 : List ℕ := [(513 : ℕ), (1025 : ℕ), (18 : ℕ), (258 : ℕ), (36 : ℕ), (1028 : ℕ), (72 : ℕ), (136 : ℕ), (272 : ℕ), (1040 : ℕ), (288 : ℕ), (544 : ℕ), (192 : ℕ), (1088 : ℕ), (640 : ℕ), (768 : ℕ)];
      ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit),
        have x4 : ℕ → Prop := fun (x4 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x4).op = PEqualNP.CircuitLowerBounds.GateOp.and;
        have x5 : ℕ → ℕ → Bool := fun (x5 x6 : ℕ) => PEqualNP.EdgeOwnership.gateVal (11 : ℕ) x3 x5 fun (x7 : Fin (11 : ℕ)) => x6.testBit ↑x7;
        have x6 : ℕ → Prop := fun (x6 : ℕ) => ∀ x7 ∈ x1, x5 x6 x7 = Bool.false;
        have x7 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (11 : ℕ) x3;
        have x8 : ℕ → Bool := fun (x8 : ℕ) => PEqualNP.MetaComplexity.circuitFun (11 : ℕ) x3 fun (x9 : Fin (11 : ℕ)) => x8.testBit ↑x9;
        ∀ (x9 x10 x21 : ℕ),
          PEqualNP.TopForm.IsAO2 (11 : ℕ) x3 →
          (11 : ℕ) ≤ x3.output ∧ x3.output < (11 : ℕ) + x3.size →
          PEqualNP.ReadTwo.isAnd x3 (x3.output - (11 : ℕ)) →
          x6 (x3.output - (11 : ℕ)) →
          x3.size ≤ (21 : ℕ) →
          x9 < x10 →
          x10 < x21 →
          x21 < x3.size →
          x4 x9 →
          x4 x10 →
          x4 x21 →
          x6 x21 →
          x7 x9 x21 →
          x7 x10 x21 →
          (∀ x17 < x3.size, x4 x17 → (x6 x17 ↔ x17 ≠ x9 ∧ x17 ≠ x10)) →
          (∀ x18 < x3.size, x4 x18 → x6 x18 → ∀ x22 < x3.size, x4 x22 → ¬x7 x18 x22) →
          ¬x7 x9 x10 →
          ¬x7 x10 x9 →
          ((∀ x22 ∈ x1, x5 x9 x22 = Bool.true → x5 x10 x22 = Bool.false) ∨ ∃ (x22 : Fin (11 : ℕ)), ∀ x23 ∈ x1, x23.testBit ↑x22 = Bool.true → x5 x9 x23 = Bool.false ∧ x5 x10 x23 = Bool.false) →
          (∀ x23 ∈ x2, x8 x23 = Bool.true) →
          (∀ x24 ∈ x1, x8 x24 = Bool.false) →
          False)
    (hOutOr :
      have x1 : List ℕ := [(15 : ℕ), (29 : ℕ), (43 : ℕ), (57 : ℕ), (71 : ℕ), (85 : ℕ), (99 : ℕ), (113 : ℕ), (135 : ℕ), (149 : ℕ), (163 : ℕ), (177 : ℕ), (269 : ℕ), (325 : ℕ), (389 : ℕ), (526 : ℕ), (540 : ℕ), (582 : ℕ), (596 : ℕ), (1066 : ℕ), (1186 : ℕ), (1288 : ℕ), (1408 : ℕ), (1546 : ℕ)];
      have x2 : List ℕ := [(513 : ℕ), (1025 : ℕ), (18 : ℕ), (258 : ℕ), (36 : ℕ), (1028 : ℕ), (72 : ℕ), (136 : ℕ), (272 : ℕ), (1040 : ℕ), (288 : ℕ), (544 : ℕ), (192 : ℕ), (1088 : ℕ), (640 : ℕ), (768 : ℕ)];
      ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit),
        have x4 : ℕ → Prop := fun (x4 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x4).op = PEqualNP.CircuitLowerBounds.GateOp.and;
        have x5 : ℕ → ℕ → Bool := fun (x5 x6 : ℕ) => PEqualNP.EdgeOwnership.gateVal (11 : ℕ) x3 x5 fun (x7 : Fin (11 : ℕ)) => x6.testBit ↑x7;
        have x6 : ℕ → Prop := fun (x6 : ℕ) => ∀ x7 ∈ x1, x5 x6 x7 = Bool.false;
        have x7 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (11 : ℕ) x3;
        have x8 : ℕ → Bool := fun (x8 : ℕ) => PEqualNP.MetaComplexity.circuitFun (11 : ℕ) x3 fun (x9 : Fin (11 : ℕ)) => x8.testBit ↑x9;
        ∀ (x9 x10 x21 : ℕ),
          PEqualNP.TopForm.IsAO2 (11 : ℕ) x3 →
          (11 : ℕ) ≤ x3.output ∧ x3.output < (11 : ℕ) + x3.size →
          PEqualNP.ReadTwo.isOr x3 (x3.output - (11 : ℕ)) →
          x3.size ≤ (21 : ℕ) →
          x9 < x10 →
          x10 < x21 →
          x21 < x3.size →
          x4 x9 →
          x4 x10 →
          x4 x21 →
          x6 x21 →
          x7 x9 x21 →
          x7 x10 x21 →
          (∀ x17 < x3.size, x4 x17 → (x6 x17 ↔ x17 ≠ x9 ∧ x17 ≠ x10)) →
          (∀ x18 < x3.size, x4 x18 → x6 x18 → ∀ x22 < x3.size, x4 x22 → ¬x7 x18 x22) →
          ¬x7 x9 x10 →
          ¬x7 x10 x9 →
          ((∀ x22 ∈ x1, x5 x9 x22 = Bool.true → x5 x10 x22 = Bool.false) ∨ ∃ (x22 : Fin (11 : ℕ)), ∀ x23 ∈ x1, x23.testBit ↑x22 = Bool.true → x5 x9 x23 = Bool.false ∧ x5 x10 x23 = Bool.false) →
          (∀ x23 ∈ x2, x8 x23 = Bool.true) →
          (∀ x24 ∈ x1, x8 x24 = Bool.false) →
          False) :
    have x1 : List ℕ := [(15 : ℕ), (29 : ℕ), (43 : ℕ), (57 : ℕ), (71 : ℕ), (85 : ℕ), (99 : ℕ), (113 : ℕ), (135 : ℕ), (149 : ℕ), (163 : ℕ), (177 : ℕ), (269 : ℕ), (325 : ℕ), (389 : ℕ), (526 : ℕ), (540 : ℕ), (582 : ℕ), (596 : ℕ), (1066 : ℕ), (1186 : ℕ), (1288 : ℕ), (1408 : ℕ), (1546 : ℕ)]; have x2 : List ℕ := [(513 : ℕ), (1025 : ℕ), (18 : ℕ), (258 : ℕ), (36 : ℕ), (1028 : ℕ), (72 : ℕ), (136 : ℕ), (272 : ℕ), (1040 : ℕ), (288 : ℕ), (544 : ℕ), (192 : ℕ), (1088 : ℕ), (640 : ℕ), (768 : ℕ)]; ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit),   have x4 : ℕ → Prop := fun (x4 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x3 x4).op = PEqualNP.CircuitLowerBounds.GateOp.and;   have x5 : ℕ → ℕ → Bool := fun (x5 x6 : ℕ) => PEqualNP.EdgeOwnership.gateVal (11 : ℕ) x3 x5 fun (x7 : Fin (11 : ℕ)) => x6.testBit ↑x7;   have x6 : ℕ → Prop := fun (x6 : ℕ) => ∀ x7 ∈ x1, x5 x6 x7 = Bool.false;   have x7 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (11 : ℕ) x3;   have x8 : ℕ → Bool := fun (x8 : ℕ) => PEqualNP.MetaComplexity.circuitFun (11 : ℕ) x3 fun (x9 : Fin (11 : ℕ)) => x8.testBit ↑x9;   ∀ (x9 x10 : ℕ), PEqualNP.TopForm.IsAO2 (11 : ℕ) x3 → x3.size ≤ (21 : ℕ) → x9 < x10 → x10 < x3.size → x4 x9 → x4 x10 → (∀ x17 < x3.size, x4 x17 → (x6 x17 ↔ x17 ≠ x9 ∧ x17 ≠ x10)) → (∀ x18 < x3.size, x4 x18 → x6 x18 → ∀ x22 < x3.size, x4 x22 → ¬x7 x18 x22) → ¬x7 x9 x10 → ¬x7 x10 x9 → (∃ x21 < x3.size, x4 x21 ∧ x6 x21 ∧ x7 x9 x21 ∧ x7 x10 x21) → ((∀ x22 ∈ x1, x5 x9 x22 = Bool.true → x5 x10 x22 = Bool.false) ∨ ∃ (x22 : Fin (11 : ℕ)), ∀ x23 ∈ x1, x23.testBit ↑x22 = Bool.true → x5 x9 x23 = Bool.false ∧ x5 x10 x23 = Bool.false) → (∀ x23 ∈ x2, x8 x23 = Bool.true) → (∀ x24 ∈ x1, x8 x24 = Bool.false) → False := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 hAO hSz h910 h10Lt hA9 hA10 hClean hTop hN910 hN109 hEx21 hDisj hPos hNeg
  let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
    fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]
  have hLen : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool),
      (gs.foldl step s).length = s.length + gs.length := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s; rw [List.foldl_nil, List.length_nil, Nat.add_zero]
    | append_singleton gs g ih =>
      intro s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((gs.foldl step s) ++ [_]).length = s.length + (gs ++ [g]).length
      rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton, ih s]
      omega
  have hPref : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool) (i : ℕ),
      i < s.length → (gs.foldl step s).getD i false = s.getD i false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s i _; rw [List.foldl_nil]
    | append_singleton gs g ih =>
      intro s i hi
      have hl : (gs.foldl step s).length = s.length + gs.length := hLen gs s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((gs.foldl step s) ++ [_]).getD i false = s.getD i false
      rw [List.getD_append _ _ _ _ (by omega)]
      exact ih s i hi
  have hOutLt : x3.output < (11 : ℕ) + x3.size := by
    by_contra hge
    have hge : (11 : ℕ) + x3.size ≤ x3.output := Nat.le_of_not_lt hge
    have h513 : x8 (513 : ℕ) = Bool.true := hPos (513 : ℕ) (List.mem_cons_self ..)
    change (x3.gates.foldl step (List.ofFn fun (i : Fin (11 : ℕ)) => (513 : ℕ).testBit ↑i)).getD x3.output false = true at h513
    have hL : (x3.gates.foldl step (List.ofFn fun (i : Fin (11 : ℕ)) => (513 : ℕ).testBit ↑i)).length = (11 : ℕ) + x3.gates.length := by
      rw [hLen, List.length_ofFn]
    have hDef : (x3.gates.foldl step (List.ofFn fun (i : Fin (11 : ℕ)) => (513 : ℕ).testBit ↑i)).getD x3.output false = false :=
      List.getD_eq_default _ _ (by change (11 : ℕ) + x3.gates.length ≤ x3.output at hge; omega)
    rw [hDef] at h513
    exact Bool.noConfusion h513
  have hBitHit : ∀ (b : Fin (11 : ℕ)), ∃ m ∈ x1, m.testBit ↑b = Bool.true := by decide
  have hOutGe : (11 : ℕ) ≤ x3.output := by
    by_contra hlt
    have hlt : x3.output < (11 : ℕ) := Nat.lt_of_not_ge hlt
    rcases hBitHit ⟨x3.output, hlt⟩ with ⟨m, hmMem, hmBit⟩
    have hmFalse : x8 m = Bool.false := hNeg m hmMem
    change (x3.gates.foldl step (List.ofFn fun (i : Fin (11 : ℕ)) => m.testBit ↑i)).getD x3.output false = false at hmFalse
    rw [hPref x3.gates _ x3.output (by rw [List.length_ofFn]; exact hlt)] at hmFalse
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hmFalse
    simp only [hlt, ↓reduceDIte, Option.getD_some] at hmFalse
    change m.testBit x3.output = false at hmFalse
    rw [hmBit] at hmFalse
    exact Bool.noConfusion hmFalse
  have hConeInv : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (cs : List (List ℕ)),
      (∀ (j : ℕ) (i : ℕ), i ∈ cs.getD j [] → i < j) →
      ∀ (j : ℕ) (i : ℕ), i ∈ (gs.foldl (PEqualNP.EdgeOwnership.coneStep (11 : ℕ)) cs).getD j [] → i < j := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro cs hcs j i hi; rw [List.foldl_nil] at hi; exact hcs j i hi
    | append_singleton gs g ih =>
      intro cs hcs j i hi
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hi
      set prev := gs.foldl (PEqualNP.EdgeOwnership.coneStep (11 : ℕ)) cs
      have hPrev : ∀ (a b : ℕ), b ∈ prev.getD a [] → b < a := ih cs hcs
      by_cases hj : j < prev.length
      · change i ∈ (prev ++ [_]).getD j [] at hi
        rw [List.getD_append _ _ _ _ hj] at hi
        exact hPrev j i hi
      · by_cases hjeq : j = prev.length
        · subst hjeq
          change i ∈ (prev ++ [_]).getD prev.length [] at hi
          rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self] at hi
          change i ∈ (g.inputs.filter (fun w => decide ((11 : ℕ) ≤ w ∧ w < (11 : ℕ) + prev.length))).flatMap (fun w => (w - (11 : ℕ)) :: prev.getD (w - (11 : ℕ)) []) at hi
          rcases List.mem_flatMap.mp hi with ⟨w, hwF, hiW⟩
          rcases List.mem_filter.mp hwF with ⟨_, hwB⟩
          have hwBounds : (11 : ℕ) ≤ w ∧ w < (11 : ℕ) + prev.length := of_decide_eq_true hwB
          rcases List.mem_cons.mp hiW with rfl | hiP
          · omega
          · have hlt : i < w - (11 : ℕ) := hPrev (w - (11 : ℕ)) i hiP
            omega
        · change i ∈ (prev ++ [_]).getD j [] at hi
          rw [List.getD_eq_default _ _ (by rw [List.length_append, List.length_singleton]; omega)] at hi
          exact False.elim (List.not_mem_nil hi)
  rcases hEx21 with ⟨x21, h21Lt, hA21, hC21, hIn9, hIn10⟩
  have h1021 : x10 < x21 :=
    hConeInv x3.gates [] (fun _ _ h => False.elim (List.not_mem_nil h)) x21 x10 hIn10
  have hkLt : x3.output - (11 : ℕ) < x3.gates.length := by
    change x3.output < (11 : ℕ) + x3.gates.length at hOutLt
    omega
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt x3 (x3.output - (11 : ℕ)) = x3.gates[x3.output - (11 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  rcases hAO.1 (x3.gates[x3.output - (11 : ℕ)]'hkLt) (List.getElem_mem hkLt) with hAnd | hOr
  · have hOutClean : x6 (x3.output - (11 : ℕ)) := by
      intro m hm
      have hEq : x5 (x3.output - (11 : ℕ)) m = x8 m := by
        change (x3.wires (List.ofFn fun (i : Fin (11 : ℕ)) => m.testBit ↑i)).getD ((11 : ℕ) + (x3.output - (11 : ℕ))) false =
          (x3.wires (List.ofFn fun (i : Fin (11 : ℕ)) => m.testBit ↑i)).getD x3.output false
        rw [Nat.add_sub_of_le hOutGe]
      rw [hEq]
      exact hNeg m hm
    exact hOutAnd x3 x9 x10 x21 hAO ⟨hOutGe, hOutLt⟩ ⟨hkLt, by rw [hga]; exact hAnd⟩ hOutClean hSz h910 h1021 h21Lt hA9 hA10 hA21 hC21 hIn9 hIn10 hClean hTop hN910 hN109 hDisj hPos hNeg
  · exact hOutOr x3 x9 x10 x21 hAO ⟨hOutGe, hOutLt⟩ ⟨hkLt, by rw [hga]; exact hOr⟩ hSz h910 h1021 h21Lt hA9 hA10 hA21 hC21 hIn9 hIn10 hClean hTop hN910 hN109 hDisj hPos hNeg
