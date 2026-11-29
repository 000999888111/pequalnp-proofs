import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_9446_1
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        have x2 : (Fin (14 : ℕ) → Bool) → Prop := fun (x2 : Fin (14 : ℕ) → Bool) => ∃ (x3 : Fin (7 : ℕ)) (x4 : Fin (7 : ℕ)), x3 ∈ PEqualNP.CircuitLowerBounds.fanoLines x4 ∧ x2 (Fin.castAdd (7 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (7 : ℕ) x4) = Bool.true;
        have x3 : ℕ → (Fin (14 : ℕ) → Bool) → Bool := PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1;
        have x4 : ℕ → Prop := fun (x4 : ℕ) => ∀ (x5 : Fin (14 : ℕ) → Bool), x3 x4 x5 = Bool.true → x2 x5;
        have x5 : Fin (14 : ℕ) → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput;
        have z : Fin (14 : ℕ) := (0 : Fin (14 : ℕ));
        have s : Fin (14 : ℕ) := (7 : Fin (14 : ℕ));
        have x6 : ℕ → Prop := fun (x6 : ℕ) => x3 x6 (x5 z s) = Bool.true ∧ x3 x6 (x5 z z) = Bool.false ∧ x3 x6 (x5 s s) = Bool.false;
        have x7 : ℕ → Prop := PEqualNP.ReadTwo.isAnd x1;
        have x8 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;
        have x9 : ℕ → ℕ → Prop := PEqualNP.CleanedNonEdge.OrReaches (14 : ℕ) x1;
        x1.size = (27 : ℕ) →
        x1.output = (40 : ℕ) →
        x7 (26 : ℕ) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (∀ x13 < (27 : ℕ), x8 x13 (0 : Fin (2 : ℕ)) ≠ x8 x13 (1 : Fin (2 : ℕ))) →
        (∀ (x14 : Fin (14 : ℕ) → Bool), x3 (40 : ℕ) x14 = Bool.true ↔ x2 x14) →
        (∀ x15 < (26 : ℕ), PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x15 (26 : ℕ)) →
        (∀ x16 < (27 : ℕ), x7 x16 → ∀ (x19 : Fin (2 : ℕ)), ¬x4 (x8 x16 x19)) →
        (∀ x17 < (27 : ℕ), x4 ((14 : ℕ) + x17) → (PEqualNP.TopForm.readers (14 : ℕ) x1 x17).card ≤ (1 : ℕ)) →
        ∀ (x18 x19 x20 x21 : ℕ) (x34 : Fin (2 : ℕ)),
          x7 x18 →
          ¬x4 ((14 : ℕ) + x18) →
          x6 (x8 x18 (0 : Fin (2 : ℕ))) →
          x6 (x8 x18 (1 : Fin (2 : ℕ))) →
          x7 x19 →
          x7 x20 →
          x6 ((14 : ℕ) + x19) →
          x6 ((14 : ℕ) + x20) →
          x9 (x8 x18 (0 : Fin (2 : ℕ))) x19 →
          x9 (x8 x18 (1 : Fin (2 : ℕ))) x20 →
          x7 x21 →
          (x21 = (26 : ℕ) ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x21 (26 : ℕ)) →
          x9 (x8 x21 x34) x18 →
          False)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        have x2 : (Fin (14 : ℕ) → Bool) → Prop := fun (x2 : Fin (14 : ℕ) → Bool) => ∃ (x3 : Fin (7 : ℕ)) (x4 : Fin (7 : ℕ)), x3 ∈ PEqualNP.CircuitLowerBounds.fanoLines x4 ∧ x2 (Fin.castAdd (7 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (7 : ℕ) x4) = Bool.true;
        have x3 : ℕ → (Fin (14 : ℕ) → Bool) → Bool := PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1;
        have x4 : ℕ → Prop := fun (x4 : ℕ) => ∀ (x5 : Fin (14 : ℕ) → Bool), x3 x4 x5 = Bool.true → x2 x5;
        have x5 : Fin (14 : ℕ) → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput;
        have z : Fin (14 : ℕ) := (0 : Fin (14 : ℕ));
        have s : Fin (14 : ℕ) := (7 : Fin (14 : ℕ));
        have x6 : ℕ → Prop := fun (x6 : ℕ) => x3 x6 (x5 z s) = Bool.true ∧ x3 x6 (x5 z z) = Bool.false ∧ x3 x6 (x5 s s) = Bool.false;
        have x7 : ℕ → Prop := PEqualNP.ReadTwo.isAnd x1;
        have x8 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;
        have x9 : ℕ → ℕ → Prop := PEqualNP.CleanedNonEdge.OrReaches (14 : ℕ) x1;
        x1.size = (27 : ℕ) →
        x1.output = (40 : ℕ) →
        PEqualNP.ReadTwo.isOr x1 (26 : ℕ) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (∀ x13 < (27 : ℕ), x8 x13 (0 : Fin (2 : ℕ)) ≠ x8 x13 (1 : Fin (2 : ℕ))) →
        (∀ (x14 : Fin (14 : ℕ) → Bool), x3 (40 : ℕ) x14 = Bool.true ↔ x2 x14) →
        (∀ x15 < (26 : ℕ), PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x15 (26 : ℕ)) →
        (∀ x16 < (27 : ℕ), x7 x16 → ∀ (x19 : Fin (2 : ℕ)), ¬x4 (x8 x16 x19)) →
        (∀ x17 < (27 : ℕ), x4 ((14 : ℕ) + x17) → (PEqualNP.TopForm.readers (14 : ℕ) x1 x17).card ≤ (1 : ℕ)) →
        ∀ (x18 x19 x20 x21 : ℕ) (x34 : Fin (2 : ℕ)),
          x7 x18 →
          ¬x4 ((14 : ℕ) + x18) →
          x6 (x8 x18 (0 : Fin (2 : ℕ))) →
          x6 (x8 x18 (1 : Fin (2 : ℕ))) →
          x7 x19 →
          x7 x20 →
          x6 ((14 : ℕ) + x19) →
          x6 ((14 : ℕ) + x20) →
          x9 (x8 x18 (0 : Fin (2 : ℕ))) x19 →
          x9 (x8 x18 (1 : Fin (2 : ℕ))) x20 →
          x7 x21 →
          x21 < (26 : ℕ) →
          PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x21 (26 : ℕ) →
          x9 (x8 x21 x34) x18 →
          False) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   have x2 : (Fin (14 : ℕ) → Bool) → Prop := fun (x2 : Fin (14 : ℕ) → Bool) => ∃ (x3 : Fin (7 : ℕ)) (x4 : Fin (7 : ℕ)), x3 ∈ PEqualNP.CircuitLowerBounds.fanoLines x4 ∧ x2 (Fin.castAdd (7 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (7 : ℕ) x4) = Bool.true;   have x3 : ℕ → (Fin (14 : ℕ) → Bool) → Bool := PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1;   have x4 : ℕ → Prop := fun (x4 : ℕ) => ∀ (x5 : Fin (14 : ℕ) → Bool), x3 x4 x5 = Bool.true → x2 x5;   have x5 : Fin (14 : ℕ) → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput;   have x6 : ℕ → Prop := fun (x6 : ℕ) => x3 x6 (x5 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.true ∧ x3 x6 (x5 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ))) = Bool.false ∧ x3 x6 (x5 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.false;   have x7 : ℕ → Prop := fun (x7 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x7).op = PEqualNP.CircuitLowerBounds.GateOp.and;   have x8 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;   have x9 : ℕ → ℕ → Prop := PEqualNP.CleanedNonEdge.OrReaches (14 : ℕ) x1;   have x10 : ℕ → Prop := fun (x10 : ℕ) => (14 : ℕ) + x10 = x1.output ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x10 (x1.output - (14 : ℕ));   x1.size = (27 : ℕ) → PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 → (∀ x13 < (27 : ℕ), x8 x13 (0 : Fin (2 : ℕ)) ≠ x8 x13 (1 : Fin (2 : ℕ))) → (∀ (x14 : Fin (14 : ℕ) → Bool), x3 x1.output x14 = Bool.true ↔ x2 x14) → (∀ x15 < (27 : ℕ), x10 x15) → (∀ x16 < (27 : ℕ), x7 x16 → ∀ (x19 : Fin (2 : ℕ)), ¬x4 (x8 x16 x19)) → (∀ x17 < (27 : ℕ), x4 ((14 : ℕ) + x17) → (PEqualNP.TopForm.readers (14 : ℕ) x1 x17).card ≤ (1 : ℕ)) → ∀ (x18 x19 x20 x21 : ℕ), x7 x18 → ¬x4 ((14 : ℕ) + x18) → x6 (x8 x18 (0 : Fin (2 : ℕ))) → x6 (x8 x18 (1 : Fin (2 : ℕ))) → x7 x19 → x7 x20 → x6 ((14 : ℕ) + x19) → x6 ((14 : ℕ) + x20) → x9 (x8 x18 (0 : Fin (2 : ℕ))) x19 → x9 (x8 x18 (1 : Fin (2 : ℕ))) x20 → x7 x21 → x10 x21 → (∃ (x34 : Fin (2 : ℕ)), x9 (x8 x21 x34) x18) → False := by
  intro C x2 x3 x4 x5 x6 x7 x8 x9 x10 hSz hAO2 hNe hComp hLive hNoBelow hRead1 x18 x19 x20 x21 h18 hNb18 h60 h61 h19 h20 h619 h620 h90 h91 h21 h1021 hEx34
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
  have hConeInv : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (cs : List (List ℕ)),
      (∀ (j : ℕ) (i : ℕ), i ∈ cs.getD j [] → i < j) →
      ∀ (j : ℕ) (i : ℕ), i ∈ (gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) cs).getD j [] → i < j := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro cs hcs j i hi; rw [List.foldl_nil] at hi; exact hcs j i hi
    | append_singleton gs g ih =>
      intro cs hcs j i hi
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hi
      set prev := gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) cs
      have hPrev : ∀ (a b : ℕ), b ∈ prev.getD a [] → b < a := ih cs hcs
      by_cases hj : j < prev.length
      · change i ∈ (prev ++ [_]).getD j [] at hi
        rw [List.getD_append _ _ _ _ hj] at hi
        exact hPrev j i hi
      · by_cases hjeq : j = prev.length
        · subst hjeq
          change i ∈ (prev ++ [_]).getD prev.length [] at hi
          rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self] at hi
          change i ∈ (g.inputs.filter (fun w => decide ((14 : ℕ) ≤ w ∧ w < (14 : ℕ) + prev.length))).flatMap (fun w => (w - (14 : ℕ)) :: prev.getD (w - (14 : ℕ)) []) at hi
          rcases List.mem_flatMap.mp hi with ⟨w, hwF, hiW⟩
          rcases List.mem_filter.mp hwF with ⟨_, hwB⟩
          have hwBounds : (14 : ℕ) ≤ w ∧ w < (14 : ℕ) + prev.length := of_decide_eq_true hwB
          rcases List.mem_cons.mp hiW with rfl | hiP
          · omega
          · have hlt : i < w - (14 : ℕ) := hPrev (w - (14 : ℕ)) i hiP
            omega
        · change i ∈ (prev ++ [_]).getD j [] at hi
          rw [List.getD_eq_default _ _ (by rw [List.length_append, List.length_singleton]; omega)] at hi
          exact False.elim (List.not_mem_nil hi)
  have hOutLt : C.output < (41 : ℕ) := by
    by_contra hge
    have hge : (41 : ℕ) ≤ C.output := Nat.le_of_not_lt hge
    have h07 : x2 (x5 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) :=
      ⟨(0 : Fin (7 : ℕ)), (0 : Fin (7 : ℕ)), by decide, by decide, by decide⟩
    have hT : x3 C.output (x5 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = true :=
      (hComp (x5 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)))).mpr h07
    change (C.gates.foldl step (List.ofFn (x5 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))))).getD C.output false = true at hT
    have hL : (C.gates.foldl step (List.ofFn (x5 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))))).length = (41 : ℕ) := by
      rw [hLen, List.length_ofFn]
      change (14 : ℕ) + C.size = (41 : ℕ)
      omega
    have hDef : (C.gates.foldl step (List.ofFn (x5 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))))).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hDef] at hT
    exact Bool.noConfusion hT
  have hOutGe : (14 : ℕ) ≤ C.output := by
    by_contra hlt
    have hlt : C.output < (14 : ℕ) := Nat.lt_of_not_ge hlt
    let w0 : Fin (14 : ℕ) := ⟨C.output, hlt⟩
    have hT : x3 C.output (x5 w0 w0) = true := by
      change (C.gates.foldl step (List.ofFn (x5 w0 w0))).getD C.output false = true
      rw [hPref C.gates _ C.output (by rw [List.length_ofFn]; exact hlt)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [hlt, ↓reduceDIte, Option.getD_some]
      exact decide_eq_true (Or.inl rfl)
    rcases (hComp (x5 w0 w0)).mp hT with ⟨p, l, _, hp, hl⟩
    have hpw : Fin.castAdd (7 : ℕ) p = w0 := by
      rcases of_decide_eq_true hp with h | h <;> exact h
    have hlw : Fin.natAdd (7 : ℕ) l = w0 := by
      rcases of_decide_eq_true hl with h | h <;> exact h
    have hval := congrArg Fin.val (hpw.trans hlw.symm)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  have hOutEq : C.output = (40 : ℕ) := by
    rcases hLive (26 : ℕ) (by omega) with hEq | hIn
    · omega
    · have hlt := hConeInv C.gates [] (fun _ _ h => False.elim (List.not_mem_nil h)) (C.output - (14 : ℕ)) (26 : ℕ) hIn
      omega
  have hComp40 : ∀ (x14 : Fin (14 : ℕ) → Bool), x3 (40 : ℕ) x14 = Bool.true ↔ x2 x14 := by
    intro f
    have h := hComp f
    rw [hOutEq] at h
    exact h
  have hLive26 : ∀ x15 < (26 : ℕ), PEqualNP.EdgeOwnership.InCone (14 : ℕ) C x15 (26 : ℕ) := by
    intro x15 hx15
    rcases hLive x15 (by omega) with hEq | hIn
    · omega
    · rw [hOutEq] at hIn
      exact hIn
  rcases hEx34 with ⟨x34, hx34⟩
  have h26Lt : (26 : ℕ) < C.gates.length := by
    change C.gates.length = (27 : ℕ) at hSz
    omega
  have hga26 : PEqualNP.MetaComplexity.NestedCover.gateAt C (26 : ℕ) = C.gates[(26 : ℕ)]'h26Lt :=
    List.getD_eq_getElem _ _ h26Lt
  have hToIsAnd : ∀ j : ℕ, x7 j → PEqualNP.ReadTwo.isAnd C j := by
    intro j hj
    refine ⟨?_, hj⟩
    by_contra hge
    have hge : C.gates.length ≤ j := Nat.le_of_not_lt hge
    have hdef : PEqualNP.MetaComplexity.NestedCover.gateAt C j = { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [] } :=
      List.getD_eq_default C.gates _ hge
    have hj' : (PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = PEqualNP.CircuitLowerBounds.GateOp.and := hj
    rw [hdef] at hj'
    exact PEqualNP.CircuitLowerBounds.GateOp.noConfusion hj'
  have hNoBelow' : ∀ x16 < (27 : ℕ), PEqualNP.ReadTwo.isAnd C x16 → ∀ (x19 : Fin (2 : ℕ)), ¬x4 (x8 x16 x19) :=
    fun x16 h16 hA => hNoBelow x16 h16 hA.2
  rcases hAO2.1 (C.gates[(26 : ℕ)]'h26Lt) (List.getElem_mem h26Lt) with hAnd | hOr
  · have h21Cone : x21 = (26 : ℕ) ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) C x21 (26 : ℕ) := by
      rcases h1021 with hEq | hIn
      · exact Or.inl (by omega)
      · rw [hOutEq] at hIn
        exact Or.inr hIn
    exact hOutAnd C hSz hOutEq ⟨h26Lt, by rw [hga26]; exact hAnd⟩ hAO2 hNe hComp40 hLive26 hNoBelow' hRead1 x18 x19 x20 x21 x34 (hToIsAnd x18 h18) hNb18 h60 h61 (hToIsAnd x19 h19) (hToIsAnd x20 h20) h619 h620 h90 h91 (hToIsAnd x21 h21) h21Cone hx34
  · have h21In : PEqualNP.EdgeOwnership.InCone (14 : ℕ) C x21 (26 : ℕ) := by
      rcases h1021 with hEq | hIn
      · have h2126 : x21 = (26 : ℕ) := by omega
        rw [h2126] at h21
        have h21' : (PEqualNP.MetaComplexity.NestedCover.gateAt C (26 : ℕ)).op = PEqualNP.CircuitLowerBounds.GateOp.and := h21
        rw [hga26, hOr] at h21'
        exact PEqualNP.CircuitLowerBounds.GateOp.noConfusion h21'
      · rw [hOutEq] at hIn
        exact hIn
    have h21Lt : x21 < (26 : ℕ) :=
      hConeInv C.gates [] (fun _ _ h => False.elim (List.not_mem_nil h)) (26 : ℕ) x21 h21In
    exact hOutOr C hSz hOutEq ⟨h26Lt, by rw [hga26]; exact hOr⟩ hAO2 hNe hComp40 hLive26 hNoBelow' hRead1 x18 x19 x20 x21 x34 (hToIsAnd x18 h18) hNb18 h60 h61 (hToIsAnd x19 h19) (hToIsAnd x20 h20) h619 h620 h90 h91 (hToIsAnd x21 h21) h21Lt h21In hx34
