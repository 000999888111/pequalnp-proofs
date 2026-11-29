import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_9095_1
    (hTwoSources :
      have x1 : Fin (7 : ℕ) → Finset (Fin (7 : ℕ)) := fun (x1 : Fin (7 : ℕ)) => {x1, x1 + (1 : Fin (7 : ℕ)), x1 + (3 : Fin (7 : ℕ))};
      ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x2 →
        (∀ x4 ∈ x2.gates, x4.inputs.Nodup) →
        (21 : ℕ) ≤ x2.size →
        x2.size ≤ (27 : ℕ) →
        (15 : ℕ) ≤ x2.output ∧ x2.output < (14 : ℕ) + x2.size →
        PEqualNP.GenericRejection.RightOnIncidentPairs x1 x2 →
        (∀ (x8 x9 : Finset (Fin (7 : ℕ))), PEqualNP.GenericRejection.IsMaximalFalse x1 x8 x9 → x2.eval (PEqualNP.GenericRejection.incidenceInput x8 x9) = Bool.false) →
        ∀ (x9 : ℕ),
          x9 < x2.size →
          (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9).op = PEqualNP.CircuitLowerBounds.GateOp.and →
          PEqualNP.EdgeOwnership.InCone (14 : ℕ) x2 x9 (x2.output - (14 : ℕ)) →
          have x12 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (x12 : ℕ) (x13 x14 : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x2 x12 (PEqualNP.EdgeOwnership.pairInput x13 x14);
          let x13 : ℕ → Prop := fun (x13 : ℕ) => x12 x13 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ x12 x13 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧ x12 x13 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false;
          have x14 : Finset ℕ := {x14 ∈ Finset.range (x9 + (1 : ℕ)) | x13 ((14 : ℕ) + x14)};
          let x15 : ℕ → ℕ → Prop := fun (x15 x16 : ℕ) => (14 : ℕ) + x15 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x16).inputs;
          x9 ∈ x14 →
          (∀ (x16 : Fin (2 : ℕ)), x13 (PEqualNP.TopForm.opnd x2 x9 x16)) →
          (2 : ℕ) ≤ {x17 ∈ x14 | (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x17).op.eval [] = Bool.true ∧ ∀ x18 ∈ x14, ¬x15 x18 x17}.card →
          False)
    (hFanout :
      have x1 : Fin (7 : ℕ) → Finset (Fin (7 : ℕ)) := fun (x1 : Fin (7 : ℕ)) => {x1, x1 + (1 : Fin (7 : ℕ)), x1 + (3 : Fin (7 : ℕ))};
      ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x2 →
        (∀ x4 ∈ x2.gates, x4.inputs.Nodup) →
        (21 : ℕ) ≤ x2.size →
        x2.size ≤ (27 : ℕ) →
        (15 : ℕ) ≤ x2.output ∧ x2.output < (14 : ℕ) + x2.size →
        PEqualNP.GenericRejection.RightOnIncidentPairs x1 x2 →
        (∀ (x8 x9 : Finset (Fin (7 : ℕ))), PEqualNP.GenericRejection.IsMaximalFalse x1 x8 x9 → x2.eval (PEqualNP.GenericRejection.incidenceInput x8 x9) = Bool.false) →
        ∀ (x9 : ℕ),
          x9 < x2.size →
          (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9).op = PEqualNP.CircuitLowerBounds.GateOp.and →
          PEqualNP.EdgeOwnership.InCone (14 : ℕ) x2 x9 (x2.output - (14 : ℕ)) →
          have x12 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (x12 : ℕ) (x13 x14 : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x2 x12 (PEqualNP.EdgeOwnership.pairInput x13 x14);
          let x13 : ℕ → Prop := fun (x13 : ℕ) => x12 x13 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ x12 x13 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧ x12 x13 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false;
          have x14 : Finset ℕ := {x14 ∈ Finset.range (x9 + (1 : ℕ)) | x13 ((14 : ℕ) + x14)};
          let x15 : ℕ → ℕ → Prop := fun (x15 x16 : ℕ) => (14 : ℕ) + x15 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x16).inputs;
          x9 ∈ x14 →
          (∀ (x16 : Fin (2 : ℕ)), x13 (PEqualNP.TopForm.opnd x2 x9 x16)) →
          ∀ x17 ∈ x14, (2 : ℕ) ≤ (Finset.filter (x15 x17) x14).card →
          False) :
    have x1 : Fin (7 : ℕ) → Finset (Fin (7 : ℕ)) := fun (x1 : Fin (7 : ℕ)) => {x1, x1 + (1 : Fin (7 : ℕ)), x1 + (3 : Fin (7 : ℕ))}; ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.TopForm.IsAO2 (14 : ℕ) x2 →     (∀ x4 ∈ x2.gates, x4.inputs.Nodup) →       (21 : ℕ) ≤ x2.size →         x2.size ≤ (27 : ℕ) →           PEqualNP.GenericRejection.RightOnIncidentPairs x1 x2 →             (∀ (x8 x9 : Finset (Fin (7 : ℕ))), PEqualNP.GenericRejection.IsMaximalFalse x1 x8 x9 → x2.eval (PEqualNP.GenericRejection.incidenceInput x8 x9) = Bool.false) →               ∀ (x9 : ℕ),                 (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9).op = PEqualNP.CircuitLowerBounds.GateOp.and →                   PEqualNP.EdgeOwnership.InCone (14 : ℕ) x2 x9 (x2.output - (14 : ℕ)) →                     have x12 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (x12 : ℕ) (x13 x14 : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x2 x12 (PEqualNP.EdgeOwnership.pairInput x13 x14);                     let x13 : ℕ → Prop := fun (x13 : ℕ) => x12 x13 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ x12 x13 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧ x12 x13 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false;                     have x14 : Finset ℕ := {x14 ∈ Finset.range (x9 + (1 : ℕ)) | x13 ((14 : ℕ) + x14)};                     let x15 : ℕ → ℕ → Prop := fun (x15 x16 : ℕ) => (14 : ℕ) + x15 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x16).inputs;                     (∀ (x16 : Fin (2 : ℕ)), x13 (PEqualNP.TopForm.opnd x2 x9 x16)) → ((2 : ℕ) ≤ {x17 ∈ x14 | (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x17).op.eval [] = Bool.true ∧ ∀ x18 ∈ x14, ¬x15 x18 x17}.card ∨ ∃ x17 ∈ x14, (2 : ℕ) ≤ (Finset.filter (x15 x17) x14).card) → False := by
  intro x1 x2 hAO2 hNodup hSzLo hSzHi hRight hMaxFalse x9 hAnd9 hCone x12 x13 x14 x15 hOpnd hDisj
  have hx9Lt : x9 < x2.size := by
    by_contra hge
    have hge : x2.gates.length ≤ x9 := Nat.le_of_not_lt hge
    have hDef : PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9 = ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩ :=
      List.getD_eq_default _ _ hge
    rw [hDef] at hAnd9
    exact PEqualNP.CircuitLowerBounds.GateOp.noConfusion hAnd9
  have hConeLen : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List (List ℕ)),
      (gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) s).length = s.length + gs.length := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s; simp
    | append_singleton gs g ih =>
      intro s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) s) ++ [_]).length = s.length + (gs ++ [g]).length
      rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton, ih s]
      omega
  have hConeZero : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate),
      (gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []).getD (0 : ℕ) [] = [] := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => rfl
    | append_singleton gs g ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hPos : (0 : ℕ) < gs.length
      · have hLenPos : (0 : ℕ) < (gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []).length := by
          rw [hConeLen]; omega
        change ((gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []) ++ [_]).getD (0 : ℕ) [] = []
        rw [List.getD_append _ _ _ _ hLenPos]
        exact ih
      · have hNil : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hNil]
        change [(g.inputs.filter (fun w => decide ((14 : ℕ) ≤ w ∧ w < (14 : ℕ) + (0 : ℕ)))).flatMap _].getD (0 : ℕ) [] = []
        have hFilt : g.inputs.filter (fun w => decide ((14 : ℕ) ≤ w ∧ w < (14 : ℕ) + (0 : ℕ))) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro w _
          change decide ((14 : ℕ) ≤ w ∧ w < (14 : ℕ) + (0 : ℕ)) ≠ true
          intro ht
          have h := of_decide_eq_true ht
          omega
        rw [hFilt]
        rfl
  have hOutBounds : (15 : ℕ) ≤ x2.output ∧ x2.output < (14 : ℕ) + x2.size := by
    have hMemCone : x9 ∈ (x2.gates.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []).getD (x2.output - (14 : ℕ)) [] := hCone
    have hPosSub : (0 : ℕ) < x2.output - (14 : ℕ) := by
      by_contra h0
      have h0 : x2.output - (14 : ℕ) = (0 : ℕ) := by omega
      rw [h0, hConeZero x2.gates] at hMemCone
      exact List.not_mem_nil hMemCone
    have hLtSub : x2.output - (14 : ℕ) < x2.size := by
      by_contra hge
      have hge : (x2.gates.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []).length ≤ x2.output - (14 : ℕ) := by
        rw [hConeLen]
        change (0 : ℕ) + x2.size ≤ x2.output - (14 : ℕ)
        omega
      rw [List.getD_eq_default _ _ hge] at hMemCone
      exact List.not_mem_nil hMemCone
    omega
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
  have hg9Eq : PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9 = x2.gates[x9]'hx9Lt :=
    List.getD_eq_getElem _ _ hx9Lt
  have hg9Len : (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9).inputs.length = (2 : ℕ) := by
    rw [hg9Eq]
    exact hAO2.2.2 (x2.gates[x9]'hx9Lt) (List.getElem_mem hx9Lt)
  let u0 : ℕ := PEqualNP.TopForm.opnd x2 x9 (0 : Fin (2 : ℕ))
  let u1 : ℕ := PEqualNP.TopForm.opnd x2 x9 (1 : Fin (2 : ℕ))
  have hg9Inputs : (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9).inputs = [u0, u1] := by
    apply List.ext_getElem
    · rw [hg9Len]; rfl
    · intro idx h1 h2
      by_cases h0 : idx = (0 : ℕ)
      · subst h0
        change (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9).inputs[(0 : ℕ)] = (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9).inputs.getD (0 : ℕ) (0 : ℕ)
        exact (List.getD_eq_getElem _ _ h1).symm
      · have h1eq : idx = (1 : ℕ) := by
          have : idx < (2 : ℕ) := by rw [hg9Len] at h1; exact h1
          omega
        subst h1eq
        change (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9).inputs[(1 : ℕ)] = (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9).inputs.getD (1 : ℕ) (0 : ℕ)
        exact (List.getD_eq_getElem _ _ h1).symm
  have hu0Lt : u0 < (14 : ℕ) + x9 :=
    hAO2.2.1 x9 hx9Lt u0 (by rw [hg9Inputs]; exact List.mem_cons_self)
  have hu1Lt : u1 < (14 : ℕ) + x9 :=
    hAO2.2.1 x9 hx9Lt u1 (by rw [hg9Inputs]; exact List.mem_cons_of_mem u0 (List.mem_cons_self))
  have hGate9Eval : ∀ (a b : Fin (14 : ℕ)),
      x12 ((14 : ℕ) + x9) a b = (x12 u0 a b && x12 u1 a b) := by
    intro a b
    let x : List Bool := List.ofFn (PEqualNP.EdgeOwnership.pairInput a b)
    have hxLen : x.length = (14 : ℕ) := List.length_ofFn
    let pre : List PEqualNP.CircuitLowerBounds.Gate := x2.gates.take x9
    let g9 : PEqualNP.CircuitLowerBounds.Gate := x2.gates[x9]'hx9Lt
    let post : List PEqualNP.CircuitLowerBounds.Gate := x2.gates.drop (x9 + (1 : ℕ))
    have hSplit : x2.gates = pre ++ [g9] ++ post := by
      have h1 : x2.gates = pre ++ x2.gates.drop x9 := (List.take_append_drop x9 x2.gates).symm
      have h2 : x2.gates.drop x9 = g9 :: post := List.drop_eq_getElem_cons hx9Lt
      rw [h1, h2, List.append_assoc]
      rfl
    let ws : List Bool := pre.foldl step x
    have hwsLen : ws.length = (14 : ℕ) + x9 := by
      have hx9LtLen : x9 < x2.gates.length := hx9Lt
      rw [hLen, hxLen, List.length_take, Nat.min_eq_left (Nat.le_of_lt hx9LtLen)]
    have hFold : x2.gates.foldl step x = post.foldl step (ws ++ [g9.op.eval (g9.inputs.map fun i => ws.getD i false)]) := by
      conv_lhs => rw [hSplit]
      rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hW9 : (x2.gates.foldl step x).getD ((14 : ℕ) + x9) false = g9.op.eval (g9.inputs.map fun i => ws.getD i false) := by
      rw [hFold, hPref post _ ((14 : ℕ) + x9) (by rw [List.length_append, List.length_singleton, hwsLen]; omega)]
      rw [List.getD_append_right _ _ _ _ (by omega), hwsLen, Nat.sub_self]
      rfl
    have hWu0 : (x2.gates.foldl step x).getD u0 false = ws.getD u0 false := by
      rw [hFold, hPref post _ u0 (by rw [List.length_append, List.length_singleton, hwsLen]; omega)]
      rw [List.getD_append _ _ _ _ (by omega)]
    have hWu1 : (x2.gates.foldl step x).getD u1 false = ws.getD u1 false := by
      rw [hFold, hPref post _ u1 (by rw [List.length_append, List.length_singleton, hwsLen]; omega)]
      rw [List.getD_append _ _ _ _ (by omega)]
    change (x2.gates.foldl step x).getD ((14 : ℕ) + x9) false =
      ((x2.gates.foldl step x).getD u0 false && (x2.gates.foldl step x).getD u1 false)
    rw [hW9, hWu0, hWu1]
    have hg9op : g9.op = PEqualNP.CircuitLowerBounds.GateOp.and := by dsimp only [g9]; rw [← hg9Eq]; exact hAnd9
    have hg9in : g9.inputs = [u0, u1] := by dsimp only [g9]; rw [← hg9Eq]; exact hg9Inputs
    rw [hg9op, hg9in]
    change (([ws.getD u0 false, ws.getD u1 false]).all id) = (ws.getD u0 false && ws.getD u1 false)
    simp only [List.all_cons, List.all_nil, id_eq, Bool.and_true]
  have hx9In14 : x9 ∈ x14 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have h0 := hOpnd (0 : Fin (2 : ℕ))
    have h1 := hOpnd (1 : Fin (2 : ℕ))
    refine ⟨?_, ?_, ?_⟩
    · rw [hGate9Eval (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)), h0.1, h1.1]; rfl
    · rw [hGate9Eval (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)), h0.2.1, h1.2.1]; rfl
    · rw [hGate9Eval (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)), h0.2.2, h1.2.2]; rfl
  rcases hDisj with hSrc | ⟨x17, hx17, hDeg17⟩
  · exact hTwoSources x2 hAO2 hNodup hSzLo hSzHi hOutBounds hRight hMaxFalse x9 hx9Lt hAnd9 hCone hx9In14 hOpnd hSrc
  · exact hFanout x2 hAO2 hNodup hSzLo hSzHi hOutBounds hRight hMaxFalse x9 hx9Lt hAnd9 hCone hx9In14 hOpnd x17 hx17 hDeg17
