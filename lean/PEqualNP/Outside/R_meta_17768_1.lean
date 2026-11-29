import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17768_1
    (hFirstOr :
      have x1 : (Fin ((13 : ℕ) + (13 : ℕ)) → Bool) → Bool := PEqualNP.ReadTwo.fpl (13 : ℕ) fun (x1 x2 : Fin (13 : ℕ)) => x1 - x2 ∈ [(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))];
      have x2 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x2 : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.TopForm.IsAO2 (26 : ℕ) x2 ∧ (∀ x3 ∈ x2.gates, x3.inputs.Nodup) ∧ (∀ (x3 : Fin (26 : ℕ) → Bool), (∀ (x4 : Fin (26 : ℕ)), x3 x4 = x1 x3 → x1 (Function.update x3 x4 !x3 x4) ≠ x1 x3) → PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 x3 = x1 x3) ∧ (0 : ℕ) < PEqualNP.TopForm.andPairs (26 : ℕ) x2 ∧ ∃ x3 < x2.size, (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x3).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ∃ (x4 : Fin (26 : ℕ) → Bool), PEqualNP.ReadTwo.wval x2 x4 ((26 : ℕ) + x3) = Bool.true ∧ PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 x4 = Bool.false;
      have x3 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) => ∃ x4 ∈ [(0 : ℕ), (13 : ℕ)], (PEqualNP.ReadK.scalarMults x3 (26 : ℕ) [(0 : ℕ), (13 : ℕ)] x4).getD x3.output Option.none = Option.some (1 : ℕ);
      ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit) (x5 x6 : Fin (26 : ℕ)),
        x4.size ≤ (63 : ℕ) →
        ((27 : ℕ) ≤ x4.output ∧ x4.output < (27 : ℕ) + x4.size) →
        (26 : ℕ) * Min.min ↑x5 ↑x6 + Max.max ↑x5 ↑x6 ∈ [(1 : ℕ), (2 : ℕ), (13 : ℕ), (14 : ℕ), (17 : ℕ), (28 : ℕ), (29 : ℕ), (40 : ℕ), (41 : ℕ), (43 : ℕ), (56 : ℕ), (60 : ℕ), (66 : ℕ), (68 : ℕ)] →
        have x10 : PEqualNP.CircuitLowerBounds.Circuit := { gates := { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [↑x5, ↑x6] : PEqualNP.CircuitLowerBounds.Gate } :: x4.gates, output := x4.output : PEqualNP.CircuitLowerBounds.Circuit };
        x2 x10 → x3 x10)
    (hFirstAnd :
      have x1 : (Fin ((13 : ℕ) + (13 : ℕ)) → Bool) → Bool := PEqualNP.ReadTwo.fpl (13 : ℕ) fun (x1 x2 : Fin (13 : ℕ)) => x1 - x2 ∈ [(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))];
      have x2 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x2 : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.TopForm.IsAO2 (26 : ℕ) x2 ∧ (∀ x3 ∈ x2.gates, x3.inputs.Nodup) ∧ (∀ (x3 : Fin (26 : ℕ) → Bool), (∀ (x4 : Fin (26 : ℕ)), x3 x4 = x1 x3 → x1 (Function.update x3 x4 !x3 x4) ≠ x1 x3) → PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 x3 = x1 x3) ∧ (0 : ℕ) < PEqualNP.TopForm.andPairs (26 : ℕ) x2 ∧ ∃ x3 < x2.size, (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x3).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ∃ (x4 : Fin (26 : ℕ) → Bool), PEqualNP.ReadTwo.wval x2 x4 ((26 : ℕ) + x3) = Bool.true ∧ PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 x4 = Bool.false;
      have x3 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) => ∃ x4 ∈ [(0 : ℕ), (13 : ℕ)], (PEqualNP.ReadK.scalarMults x3 (26 : ℕ) [(0 : ℕ), (13 : ℕ)] x4).getD x3.output Option.none = Option.some (1 : ℕ);
      ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit) (x5 x6 : Fin (26 : ℕ)),
        x4.size ≤ (63 : ℕ) →
        ((27 : ℕ) ≤ x4.output ∧ x4.output < (27 : ℕ) + x4.size) →
        (26 : ℕ) * Min.min ↑x5 ↑x6 + Max.max ↑x5 ↑x6 ∈ [(1 : ℕ), (2 : ℕ), (13 : ℕ), (14 : ℕ), (17 : ℕ), (28 : ℕ), (29 : ℕ), (40 : ℕ), (41 : ℕ), (43 : ℕ), (56 : ℕ), (60 : ℕ), (66 : ℕ), (68 : ℕ)] →
        have x10 : PEqualNP.CircuitLowerBounds.Circuit := { gates := { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [↑x5, ↑x6] : PEqualNP.CircuitLowerBounds.Gate } :: x4.gates, output := x4.output : PEqualNP.CircuitLowerBounds.Circuit };
        x2 x10 → x3 x10) :
    have x1 : (Fin ((13 : ℕ) + (13 : ℕ)) → Bool) → Bool := PEqualNP.ReadTwo.fpl (13 : ℕ) fun (x1 x2 : Fin (13 : ℕ)) => x1 - x2 ∈ [(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))]; have x2 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x2 : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.TopForm.IsAO2 (26 : ℕ) x2 ∧ (∀ x3 ∈ x2.gates, x3.inputs.Nodup) ∧ (∀ (x3 : Fin (26 : ℕ) → Bool), (∀ (x4 : Fin (26 : ℕ)), x3 x4 = x1 x3 → x1 (Function.update x3 x4 !x3 x4) ≠ x1 x3) → PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 x3 = x1 x3) ∧ (0 : ℕ) < PEqualNP.TopForm.andPairs (26 : ℕ) x2 ∧ ∃ x3 < x2.size, (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x3).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ∃ (x4 : Fin (26 : ℕ) → Bool), PEqualNP.ReadTwo.wval x2 x4 ((26 : ℕ) + x3) = Bool.true ∧ PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x2 x4 = Bool.false; have x3 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) => ∃ x4 ∈ [(0 : ℕ), (13 : ℕ)], (PEqualNP.ReadK.scalarMults x3 (26 : ℕ) [(0 : ℕ), (13 : ℕ)] x4).getD x3.output Option.none = Option.some (1 : ℕ); ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit) (x5 x6 : Fin (26 : ℕ)) (x7 : Bool),   x4.size ≤ (63 : ℕ) →     (26 : ℕ) * Min.min ↑x5 ↑x6 + Max.max ↑x5 ↑x6 ∈ [(1 : ℕ), (2 : ℕ), (13 : ℕ), (14 : ℕ), (17 : ℕ), (28 : ℕ), (29 : ℕ), (40 : ℕ), (41 : ℕ), (43 : ℕ), (56 : ℕ), (60 : ℕ), (66 : ℕ), (68 : ℕ)] →       have x10 : PEqualNP.CircuitLowerBounds.Circuit := { gates := { op := if x7 = Bool.true then PEqualNP.CircuitLowerBounds.GateOp.or else PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [↑x5, ↑x6] : PEqualNP.CircuitLowerBounds.Gate } :: x4.gates, output := x4.output : PEqualNP.CircuitLowerBounds.Circuit };       x2 x10 → x3 x10 := by
  intro x1 x2 x3 C u v b hSz hCode x10 hx2
  let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
    fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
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
  have hDiagMem : ∀ a : Fin 13, a - a ∈ [(0 : Fin 13), (1 : Fin 13), (3 : Fin 13), (9 : Fin 13)] := by
    decide
  have hDiagEval : ∀ a : Fin 13,
      PEqualNP.MetaComplexity.circuitFun 26 x10 (fun k => decide (k = Fin.castAdd 13 a ∨ k = Fin.natAdd 13 a)) = true := by
    intro a
    let fa : Fin 26 → Bool := fun k => decide (k = Fin.castAdd 13 a ∨ k = Fin.natAdd 13 a)
    have hfaT : x1 fa = true :=
      decide_eq_true ⟨a, a, hDiagMem a, decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)⟩
    have hCrit : ∀ j : Fin 26, fa j = x1 fa → x1 (Function.update fa j (!fa j)) ≠ x1 fa := by
      intro j hj hEq
      rw [hfaT] at hj hEq
      have hUpT : x1 (Function.update fa j false) = true := by
        rw [hj] at hEq
        exact hEq
      obtain ⟨p, l, _, hp, hl⟩ := of_decide_eq_true hUpT
      rcases of_decide_eq_true hj with hjP | hjL
      · by_cases hpa : p = a
        · have hpc : Fin.castAdd 13 p = j := by rw [hpa, hjP]
          rw [hpc, Function.update_self] at hp
          exact Bool.noConfusion hp
        · have hne : Fin.castAdd 13 p ≠ j := by
            intro h
            rw [hjP] at h
            exact hpa (Fin.ext (by have := congrArg Fin.val h; simp only [Fin.val_castAdd] at this; exact this))
          rw [Function.update_of_ne hne] at hp
          rcases of_decide_eq_true hp with h1 | h2
          · exact hpa (Fin.ext (by have := congrArg Fin.val h1; simp only [Fin.val_castAdd] at this; exact this))
          · have hv := congrArg Fin.val h2
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            omega
      · by_cases hla : l = a
        · have hlc : Fin.natAdd 13 l = j := by rw [hla, hjL]
          rw [hlc, Function.update_self] at hl
          exact Bool.noConfusion hl
        · have hne : Fin.natAdd 13 l ≠ j := by
            intro h
            rw [hjL] at h
            exact hla (Fin.ext (by have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; omega))
          rw [Function.update_of_ne hne] at hl
          rcases of_decide_eq_true hl with h1 | h2
          · have hv := congrArg Fin.val h1
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            omega
          · exact hla (Fin.ext (by have := congrArg Fin.val h2; simp only [Fin.val_natAdd] at this; omega))
    exact (hx2.2.2.1 fa hCrit).trans hfaT
  have hOutLt : C.output < 27 + C.size := by
    by_contra hge
    have hge : 27 + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hT : (x10.gates.foldl step (List.ofFn fun k : Fin 26 => decide (k = Fin.castAdd 13 (0 : Fin 13) ∨ k = Fin.natAdd 13 (0 : Fin 13)))).getD C.output false = true :=
      hDiagEval 0
    have hl : (x10.gates.foldl step (List.ofFn fun k : Fin 26 => decide (k = Fin.castAdd 13 (0 : Fin 13) ∨ k = Fin.natAdd 13 (0 : Fin 13)))).length = 27 + C.size := by
      rw [hLen, List.length_ofFn]
      change 26 + (C.gates.length + 1) = 27 + C.gates.length
      omega
    have hF : (x10.gates.foldl step (List.ofFn fun k : Fin 26 => decide (k = Fin.castAdd 13 (0 : Fin 13) ∨ k = Fin.natAdd 13 (0 : Fin 13)))).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hF] at hT
    exact Bool.noConfusion hT
  have hAvoid1 : ∀ w : Fin 26, ∃ a : Fin 13, w ≠ Fin.castAdd 13 a ∧ w ≠ Fin.natAdd 13 a := by
    decide
  have hAvoid2 : ∀ u v : Fin 26, ∃ a : Fin 13,
      u ≠ Fin.castAdd 13 a ∧ u ≠ Fin.natAdd 13 a ∧ v ≠ Fin.castAdd 13 a ∧ v ≠ Fin.natAdd 13 a := by
    decide
  have hOutGe26 : 26 ≤ C.output := by
    by_contra hlt
    have hlt : C.output < 26 := Nat.lt_of_not_ge hlt
    obtain ⟨a, ha1, ha2⟩ := hAvoid1 ⟨C.output, hlt⟩
    let fa : Fin 26 → Bool := fun k => decide (k = Fin.castAdd 13 a ∨ k = Fin.natAdd 13 a)
    have hT : (x10.gates.foldl step (List.ofFn fa)).getD C.output false = true := hDiagEval a
    rw [hPref x10.gates (List.ofFn fa) C.output (by rw [List.length_ofFn]; exact hlt)] at hT
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hT
    simp only [hlt, ↓reduceDIte, Option.getD_some] at hT
    rcases of_decide_eq_true hT with h1 | h2
    · exact ha1 h1
    · exact ha2 h2
  have hOutNe26 : C.output ≠ 26 := by
    intro hEq26
    obtain ⟨a, hu1, hu2, hv1, hv2⟩ := hAvoid2 u v
    let fa : Fin 26 → Bool := fun k => decide (k = Fin.castAdd 13 a ∨ k = Fin.natAdd 13 a)
    have hT0 : (x10.gates.foldl step (List.ofFn fa)).getD C.output false = true := hDiagEval a
    have hT : (x10.gates.foldl step (List.ofFn fa)).getD 26 false = true := by
      rw [hEq26] at hT0
      exact hT0
    let g0 : PEqualNP.CircuitLowerBounds.Gate :=
      { op := if b = Bool.true then PEqualNP.CircuitLowerBounds.GateOp.or else PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [↑u, ↑v] }
    have hfold : x10.gates.foldl step (List.ofFn fa) = C.gates.foldl step (step (List.ofFn fa) g0) := rfl
    rw [hfold] at hT
    have hstepLen : (step (List.ofFn fa) g0).length = 27 := by
      simp only [step, List.length_append, List.length_ofFn, List.length_singleton]
    rw [hPref C.gates (step (List.ofFn fa) g0) 26 (by omega)] at hT
    have hget26 : (step (List.ofFn fa) g0).getD 26 false = g0.op.eval [(List.ofFn fa).getD u.val false, (List.ofFn fa).getD v.val false] := by
      change ((List.ofFn fa) ++ [g0.op.eval (g0.inputs.map fun i => (List.ofFn fa).getD i false)]).getD 26 false = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [List.length_ofFn]; exact le_rfl)]
      simp only [List.length_ofFn, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, g0, List.map_cons, List.map_nil]
    rw [hget26] at hT
    have huF : (List.ofFn fa).getD u.val false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [u.isLt, ↓reduceDIte, Option.getD_some]
      exact decide_eq_false (by rintro (h | h); exact hu1 h; exact hu2 h)
    have hvF : (List.ofFn fa).getD v.val false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [v.isLt, ↓reduceDIte, Option.getD_some]
      exact decide_eq_false (by rintro (h | h); exact hv1 h; exact hv2 h)
    rw [huF, hvF] at hT
    cases b <;> exact Bool.noConfusion hT
  have hOutGe27 : 27 ≤ C.output := by omega
  cases b
  · exact hFirstAnd C u v hSz ⟨hOutGe27, hOutLt⟩ hCode hx2
  · exact hFirstOr C u v hSz ⟨hOutGe27, hOutLt⟩ hCode hx2
