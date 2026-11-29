import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_9444_2
    (hDirectAA :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        have x2 : (Fin (14 : ℕ) → Bool) → Prop := fun (f : Fin (14 : ℕ) → Bool) => ∃ (a b : Fin (7 : ℕ)), a ∈ PEqualNP.CircuitLowerBounds.fanoLines b ∧ f (Fin.castAdd (7 : ℕ) a) = Bool.true ∧ f (Fin.natAdd (7 : ℕ) b) = Bool.true;
        have x3 : ℕ → (Fin (14 : ℕ) → Bool) → Bool := PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1;
        have x4 : ℕ → Prop := fun (w : ℕ) => ∀ (f : Fin (14 : ℕ) → Bool), x3 w f = Bool.true → x2 f;
        have x5 : Fin (14 : ℕ) → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput;
        have x6 : ℕ → Prop := fun (w : ℕ) => x3 w (x5 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.true ∧ x3 w (x5 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ))) = Bool.false ∧ x3 w (x5 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.false;
        have x8 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;
        x1.size = (27 : ℕ) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (∀ g < (27 : ℕ), x8 g (0 : Fin (2 : ℕ)) ≠ x8 g (1 : Fin (2 : ℕ))) →
        (∀ (f : Fin (14 : ℕ) → Bool), x3 (40 : ℕ) f = Bool.true ↔ x2 f) →
        (∀ g < (26 : ℕ), PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 g (26 : ℕ)) →
        (∀ g < (27 : ℕ), PEqualNP.ReadTwo.isAnd x1 g → ∀ (d : Fin (2 : ℕ)), ¬x4 (x8 g d)) →
        (∀ g < (27 : ℕ), x4 ((14 : ℕ) + g) → (PEqualNP.TopForm.readers (14 : ℕ) x1 g).card ≤ (1 : ℕ)) →
        ∀ (x17 x18 x19 : ℕ),
          PEqualNP.ReadTwo.isAnd x1 x17 →
          x4 ((14 : ℕ) + x17) →
          PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x17 (26 : ℕ) →
          PEqualNP.ReadTwo.isAnd x1 x18 →
          PEqualNP.ReadTwo.isAnd x1 x19 →
          x18 ≠ x19 →
          x6 ((14 : ℕ) + x18) →
          x6 ((14 : ℕ) + x19) →
          x8 x17 (0 : Fin (2 : ℕ)) = (14 : ℕ) + x18 →
          x8 x17 (1 : Fin (2 : ℕ)) = (14 : ℕ) + x19 →
          False)
    (hOr0 :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        have x2 : (Fin (14 : ℕ) → Bool) → Prop := fun (f : Fin (14 : ℕ) → Bool) => ∃ (a b : Fin (7 : ℕ)), a ∈ PEqualNP.CircuitLowerBounds.fanoLines b ∧ f (Fin.castAdd (7 : ℕ) a) = Bool.true ∧ f (Fin.natAdd (7 : ℕ) b) = Bool.true;
        have x3 : ℕ → (Fin (14 : ℕ) → Bool) → Bool := PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1;
        have x4 : ℕ → Prop := fun (w : ℕ) => ∀ (f : Fin (14 : ℕ) → Bool), x3 w f = Bool.true → x2 f;
        have x5 : Fin (14 : ℕ) → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput;
        have x6 : ℕ → Prop := fun (w : ℕ) => x3 w (x5 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.true ∧ x3 w (x5 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ))) = Bool.false ∧ x3 w (x5 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.false;
        have x8 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;
        x1.size = (27 : ℕ) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (∀ g < (27 : ℕ), x8 g (0 : Fin (2 : ℕ)) ≠ x8 g (1 : Fin (2 : ℕ))) →
        (∀ (f : Fin (14 : ℕ) → Bool), x3 (40 : ℕ) f = Bool.true ↔ x2 f) →
        (∀ g < (26 : ℕ), PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 g (26 : ℕ)) →
        (∀ g < (27 : ℕ), PEqualNP.ReadTwo.isAnd x1 g → ∀ (d : Fin (2 : ℕ)), ¬x4 (x8 g d)) →
        (∀ g < (27 : ℕ), x4 ((14 : ℕ) + g) → (PEqualNP.TopForm.readers (14 : ℕ) x1 g).card ≤ (1 : ℕ)) →
        ∀ (x17 x18 x19 : ℕ),
          PEqualNP.ReadTwo.isAnd x1 x17 →
          x4 ((14 : ℕ) + x17) →
          PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x17 (26 : ℕ) →
          PEqualNP.ReadTwo.isOr x1 (x8 x17 (0 : Fin (2 : ℕ)) - (14 : ℕ)) →
          x6 (x8 x17 (0 : Fin (2 : ℕ))) →
          x6 (x8 x17 (1 : Fin (2 : ℕ))) →
          PEqualNP.ReadTwo.isAnd x1 x18 →
          PEqualNP.ReadTwo.isAnd x1 x19 →
          x18 ≠ x19 →
          x6 ((14 : ℕ) + x18) →
          x6 ((14 : ℕ) + x19) →
          PEqualNP.CleanedNonEdge.OrReaches (14 : ℕ) x1 (x8 x17 (0 : Fin (2 : ℕ))) x18 →
          PEqualNP.CleanedNonEdge.OrReaches (14 : ℕ) x1 (x8 x17 (1 : Fin (2 : ℕ))) x19 →
          False)
    (hAnd0Or1 :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        have x2 : (Fin (14 : ℕ) → Bool) → Prop := fun (f : Fin (14 : ℕ) → Bool) => ∃ (a b : Fin (7 : ℕ)), a ∈ PEqualNP.CircuitLowerBounds.fanoLines b ∧ f (Fin.castAdd (7 : ℕ) a) = Bool.true ∧ f (Fin.natAdd (7 : ℕ) b) = Bool.true;
        have x3 : ℕ → (Fin (14 : ℕ) → Bool) → Bool := PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1;
        have x4 : ℕ → Prop := fun (w : ℕ) => ∀ (f : Fin (14 : ℕ) → Bool), x3 w f = Bool.true → x2 f;
        have x5 : Fin (14 : ℕ) → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput;
        have x6 : ℕ → Prop := fun (w : ℕ) => x3 w (x5 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.true ∧ x3 w (x5 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ))) = Bool.false ∧ x3 w (x5 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.false;
        have x8 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;
        x1.size = (27 : ℕ) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (∀ g < (27 : ℕ), x8 g (0 : Fin (2 : ℕ)) ≠ x8 g (1 : Fin (2 : ℕ))) →
        (∀ (f : Fin (14 : ℕ) → Bool), x3 (40 : ℕ) f = Bool.true ↔ x2 f) →
        (∀ g < (26 : ℕ), PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 g (26 : ℕ)) →
        (∀ g < (27 : ℕ), PEqualNP.ReadTwo.isAnd x1 g → ∀ (d : Fin (2 : ℕ)), ¬x4 (x8 g d)) →
        (∀ g < (27 : ℕ), x4 ((14 : ℕ) + g) → (PEqualNP.TopForm.readers (14 : ℕ) x1 g).card ≤ (1 : ℕ)) →
        ∀ (x17 x18 x19 : ℕ),
          PEqualNP.ReadTwo.isAnd x1 x17 →
          x4 ((14 : ℕ) + x17) →
          PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x17 (26 : ℕ) →
          x8 x17 (0 : Fin (2 : ℕ)) = (14 : ℕ) + x18 →
          PEqualNP.ReadTwo.isOr x1 (x8 x17 (1 : Fin (2 : ℕ)) - (14 : ℕ)) →
          x6 (x8 x17 (1 : Fin (2 : ℕ))) →
          PEqualNP.ReadTwo.isAnd x1 x18 →
          PEqualNP.ReadTwo.isAnd x1 x19 →
          x18 ≠ x19 →
          x6 ((14 : ℕ) + x18) →
          x6 ((14 : ℕ) + x19) →
          PEqualNP.CleanedNonEdge.OrReaches (14 : ℕ) x1 (x8 x17 (1 : Fin (2 : ℕ))) x19 →
          False) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   have x2 : (Fin (14 : ℕ) → Bool) → Prop := fun (x2 : Fin (14 : ℕ) → Bool) => ∃ (x3 : Fin (7 : ℕ)) (x4 : Fin (7 : ℕ)), x3 ∈ PEqualNP.CircuitLowerBounds.fanoLines x4 ∧ x2 (Fin.castAdd (7 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (7 : ℕ) x4) = Bool.true;   have x3 : ℕ → (Fin (14 : ℕ) → Bool) → Bool := PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1;   have x4 : ℕ → Prop := fun (x4 : ℕ) => ∀ (x5 : Fin (14 : ℕ) → Bool), x3 x4 x5 = Bool.true → x2 x5;   have x5 : Fin (14 : ℕ) → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput;   have x6 : ℕ → Prop := fun (x6 : ℕ) => x3 x6 (x5 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.true ∧ x3 x6 (x5 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ))) = Bool.false ∧ x3 x6 (x5 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.false;   have x7 : ℕ → Prop := fun (x7 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x7).op = PEqualNP.CircuitLowerBounds.GateOp.and;   have x8 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;   have x9 : ℕ → ℕ → Prop := PEqualNP.CleanedNonEdge.OrReaches (14 : ℕ) x1;   x1.size = (27 : ℕ) → PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 → (∀ x12 < (27 : ℕ), x8 x12 (0 : Fin (2 : ℕ)) ≠ x8 x12 (1 : Fin (2 : ℕ))) → (∀ (x13 : Fin (14 : ℕ) → Bool), x3 x1.output x13 = Bool.true ↔ x2 x13) → (∀ x14 < (27 : ℕ), (14 : ℕ) + x14 = x1.output ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x14 (x1.output - (14 : ℕ))) → (∀ x15 < (27 : ℕ), x7 x15 → ∀ (x18 : Fin (2 : ℕ)), ¬x4 (x8 x15 x18)) → (∀ x16 < (27 : ℕ), x4 ((14 : ℕ) + x16) → (PEqualNP.TopForm.readers (14 : ℕ) x1 x16).card ≤ (1 : ℕ)) → ∀ (x17 x18 x19 : ℕ), x7 x17 → x4 ((14 : ℕ) + x17) → PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x17 (x1.output - (14 : ℕ)) → x6 (x8 x17 (0 : Fin (2 : ℕ))) → x6 (x8 x17 (1 : Fin (2 : ℕ))) → x7 x18 → x7 x19 → x18 ≠ x19 → x6 ((14 : ℕ) + x18) → x6 ((14 : ℕ) + x19) → x9 (x8 x17 (0 : Fin (2 : ℕ))) x18 → x9 (x8 x17 (1 : Fin (2 : ℕ))) x19 → False := by
  intro C x2 x3 x4 x5 x6 x7 x8 x9 hSz hAO hNoSelf hFano hCone hNoSub hRdr x17 x18 x19 h7_17 h4_17 hCone17 h6_0 h6_1 h7_18 h7_19 hNe h6_18 h6_19 h9_0 h9_1
  have hConeInv : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate),
      (gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []).length = gs.length ∧
      ∀ (j : ℕ), j < gs.length → ∀ i ∈ (gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []).getD j [], i < j := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => refine ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | append_singleton gs g ih =>
      rcases ih with ⟨ihLen, ihLt⟩
      have hStep : (gs ++ [g]).foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) [] =
          PEqualNP.EdgeOwnership.coneStep (14 : ℕ) (gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []) g := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hStep]
      change ((gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []) ++ [_]).length = (gs ++ [g]).length ∧ _
      refine ⟨by rw [List.length_append, List.length_append, ihLen, List.length_singleton, List.length_singleton], ?_⟩
      intro j hj i hi
      rw [List.length_append, List.length_singleton] at hj
      change i ∈ ((gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []) ++
        [(g.inputs.filter (fun w => decide ((14 : ℕ) ≤ w ∧ w < (14 : ℕ) + (gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []).length))).flatMap
          (fun w => (w - (14 : ℕ)) :: (gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []).getD (w - (14 : ℕ)) [])]).getD j [] at hi
      by_cases hjLt : j < gs.length
      · rw [List.getD_append _ _ _ _ (by omega)] at hi
        exact ihLt j hjLt i hi
      · have hjEq : j = gs.length := by omega
        subst hjEq
        rw [List.getD_append_right _ _ _ _ (by omega), ihLen, Nat.sub_self] at hi
        change i ∈ (g.inputs.filter (fun w => decide ((14 : ℕ) ≤ w ∧ w < (14 : ℕ) + gs.length))).flatMap
          (fun w => (w - (14 : ℕ)) :: (gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []).getD (w - (14 : ℕ)) []) at hi
        rcases List.mem_flatMap.mp hi with ⟨w, hwFilt, hiMem⟩
        have hwB : (14 : ℕ) ≤ w ∧ w < (14 : ℕ) + gs.length :=
          of_decide_eq_true (List.mem_filter.mp hwFilt).2
        rcases List.mem_cons.mp hiMem with rfl | hiSub
        · omega
        · have := ihLt (w - (14 : ℕ)) (by omega) i hiSub
          omega
  have hOrInv : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate),
      (gs.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []).length = gs.length ∧
      ∀ (j : ℕ) (hj : j < gs.length),
        (∀ i ∈ (gs.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []).getD j [], i ≤ j) ∧
        ((gs[j]'hj).op ≠ PEqualNP.CircuitLowerBounds.GateOp.or →
          (gs.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []).getD j [] = [j]) := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => refine ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | append_singleton gs g ih =>
      rcases ih with ⟨ihLen, ihProp⟩
      have hStep : (gs ++ [g]).foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) [] =
          PEqualNP.CleanedNonEdge.orStep (14 : ℕ) (gs.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []) g := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hStep]
      change ((gs.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []) ++ [_]).length = (gs ++ [g]).length ∧ _
      refine ⟨by rw [List.length_append, List.length_append, ihLen, List.length_singleton, List.length_singleton], ?_⟩
      intro j hj
      have hjLen : j < gs.length + (1 : ℕ) := by rw [List.length_append, List.length_singleton] at hj; exact hj
      by_cases hjLt : j < gs.length
      · have hgd : (PEqualNP.CleanedNonEdge.orStep (14 : ℕ) (gs.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []) g).getD j [] =
            (gs.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []).getD j [] := by
          change ((gs.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []) ++ [_]).getD j [] = _
          exact List.getD_append _ _ _ _ (by omega)
        have hgEq : (gs ++ [g])[j]'hj = gs[j]'hjLt := List.getElem_append_left hjLt
        constructor
        · intro i hi
          rw [hgd] at hi
          exact (ihProp j hjLt).1 i hi
        · intro hNotOr
          rw [hgEq] at hNotOr
          rw [hgd]
          exact (ihProp j hjLt).2 hNotOr
      · have hjEq : j = gs.length := by omega
        subst hjEq
        letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
        have hgd : (PEqualNP.CleanedNonEdge.orStep (14 : ℕ) (gs.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []) g).getD gs.length [] =
            gs.length ::
              (if g.op = PEqualNP.CircuitLowerBounds.GateOp.or then
                (g.inputs.filter (fun w => decide ((14 : ℕ) ≤ w ∧ w < (14 : ℕ) + gs.length))).flatMap
                  (fun w => (gs.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []).getD (w - (14 : ℕ)) [])
                else []) := by
          change ((gs.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []) ++
            [(gs.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []).length ::
              (if g.op = PEqualNP.CircuitLowerBounds.GateOp.or then
                (g.inputs.filter (fun w => decide ((14 : ℕ) ≤ w ∧ w < (14 : ℕ) + (gs.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []).length))).flatMap
                  (fun w => (gs.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []).getD (w - (14 : ℕ)) [])
                else [])]).getD gs.length [] = _
          rw [List.getD_append_right _ _ _ _ (by omega), ihLen, Nat.sub_self]
          rfl
        have hgEq : (gs ++ [g])[gs.length]'hj = g := by
          rw [List.getElem_append_right (Nat.le_refl gs.length)]
          simp
        constructor
        · intro i hi
          rw [hgd] at hi
          rcases List.mem_cons.mp hi with rfl | hiTail
          · exact Nat.le_refl _
          · by_cases hgOr : g.op = PEqualNP.CircuitLowerBounds.GateOp.or
            · rw [if_pos hgOr] at hiTail
              rcases List.mem_flatMap.mp hiTail with ⟨w, hwFilt, hiMem⟩
              have hwB : (14 : ℕ) ≤ w ∧ w < (14 : ℕ) + gs.length :=
                of_decide_eq_true (List.mem_filter.mp hwFilt).2
              have := (ihProp (w - (14 : ℕ)) (by omega)).1 i hiMem
              omega
            · rw [if_neg hgOr] at hiTail
              exact False.elim (List.not_mem_nil hiTail)
        · intro hNotOr
          rw [hgEq] at hNotOr
          rw [hgd, if_neg hNotOr]
  have hOutEq : C.output = (40 : ℕ) := by
    rcases hCone (26 : ℕ) (by omega) with hEq | hIn
    · omega
    · by_cases hOutLt : C.output - (14 : ℕ) < C.gates.length
      · have hLt := (hConeInv C.gates).2 (C.output - (14 : ℕ)) hOutLt (26 : ℕ) hIn
        change C.gates.length = (27 : ℕ) at hSz
        omega
      · have hNil : (PEqualNP.EdgeOwnership.cones (14 : ℕ) C).getD (C.output - (14 : ℕ)) [] = [] :=
          List.getD_eq_default _ _ (by change (C.gates.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []).length ≤ C.output - (14 : ℕ); rw [(hConeInv C.gates).1]; omega)
        change (26 : ℕ) ∈ (PEqualNP.EdgeOwnership.cones (14 : ℕ) C).getD (C.output - (14 : ℕ)) [] at hIn
        rw [hNil] at hIn
        exact False.elim (List.not_mem_nil hIn)
  have hFano40 : ∀ (f : Fin (14 : ℕ) → Bool), x3 (40 : ℕ) f = Bool.true ↔ x2 f := by
    rw [← hOutEq]
    exact hFano
  have hCone26 : ∀ g < (26 : ℕ), PEqualNP.EdgeOwnership.InCone (14 : ℕ) C g (26 : ℕ) := by
    intro g hg
    rcases hCone g (by omega) with hEq | hIn
    · omega
    · rw [hOutEq] at hIn
      exact hIn
  have hCone17' : PEqualNP.EdgeOwnership.InCone (14 : ℕ) C x17 (26 : ℕ) := by
    rw [hOutEq] at hCone17
    exact hCone17
  have hx17Lt : x17 < C.gates.length := by
    have h26Lt : (26 : ℕ) < C.gates.length := by change C.gates.length = (27 : ℕ) at hSz; omega
    have := (hConeInv C.gates).2 (26 : ℕ) h26Lt x17 hCone17'
    omega
  have hOpndLt : ∀ d : Fin (2 : ℕ), x8 x17 d < (14 : ℕ) + x17 := by
    intro d
    have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C x17 = C.gates[x17]'hx17Lt :=
      List.getD_eq_getElem _ _ hx17Lt
    have hLen2 : (PEqualNP.MetaComplexity.NestedCover.gateAt C x17).inputs.length = (2 : ℕ) := by
      rw [hga]
      exact hAO.2.2 (C.gates[x17]'hx17Lt) (List.getElem_mem hx17Lt)
    have hMem : x8 x17 d ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C x17).inputs := by
      change (PEqualNP.MetaComplexity.NestedCover.gateAt C x17).inputs.getD d.val (0 : ℕ) ∈ _
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem (by omega)
    exact hAO.2.1 x17 hx17Lt _ hMem
  have hk0Lt : x8 x17 (0 : Fin (2 : ℕ)) - (14 : ℕ) < C.gates.length := by
    have := hOpndLt (0 : Fin (2 : ℕ))
    have := h9_0.1
    omega
  have hk1Lt : x8 x17 (1 : Fin (2 : ℕ)) - (14 : ℕ) < C.gates.length := by
    have := hOpndLt (1 : Fin (2 : ℕ))
    have := h9_1.1
    omega
  have hx18Lt : x18 < C.gates.length := by
    have := (hOrInv C.gates).2 (x8 x17 (0 : Fin (2 : ℕ)) - (14 : ℕ)) hk0Lt
    have hle := this.1 x18 h9_0.2
    omega
  have hx19Lt : x19 < C.gates.length := by
    have := (hOrInv C.gates).2 (x8 x17 (1 : Fin (2 : ℕ)) - (14 : ℕ)) hk1Lt
    have hle := this.1 x19 h9_1.2
    omega
  have hNoSub' : ∀ g < (27 : ℕ), PEqualNP.ReadTwo.isAnd C g → ∀ (d : Fin (2 : ℕ)), ¬x4 (x8 g d) :=
    fun g hg hAnd => hNoSub g hg hAnd.2
  have hga0 : PEqualNP.MetaComplexity.NestedCover.gateAt C (x8 x17 (0 : Fin (2 : ℕ)) - (14 : ℕ)) = C.gates[x8 x17 (0 : Fin (2 : ℕ)) - (14 : ℕ)]'hk0Lt :=
    List.getD_eq_getElem _ _ hk0Lt
  have hga1 : PEqualNP.MetaComplexity.NestedCover.gateAt C (x8 x17 (1 : Fin (2 : ℕ)) - (14 : ℕ)) = C.gates[x8 x17 (1 : Fin (2 : ℕ)) - (14 : ℕ)]'hk1Lt :=
    List.getD_eq_getElem _ _ hk1Lt
  rcases hAO.1 (C.gates[x8 x17 (0 : Fin (2 : ℕ)) - (14 : ℕ)]'hk0Lt) (List.getElem_mem hk0Lt) with h0And | h0Or
  · have hEq0 : x8 x17 (0 : Fin (2 : ℕ)) = (14 : ℕ) + x18 := by
      have hNotOr : (C.gates[x8 x17 (0 : Fin (2 : ℕ)) - (14 : ℕ)]'hk0Lt).op ≠ PEqualNP.CircuitLowerBounds.GateOp.or := by
        rw [h0And]
        exact fun h => PEqualNP.CircuitLowerBounds.GateOp.noConfusion h
      have hSing := ((hOrInv C.gates).2 (x8 x17 (0 : Fin (2 : ℕ)) - (14 : ℕ)) hk0Lt).2 hNotOr
      have hMem : x18 ∈ [x8 x17 (0 : Fin (2 : ℕ)) - (14 : ℕ)] := by
        have h2 := h9_0.2
        change x18 ∈ (C.gates.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []).getD (x8 x17 (0 : Fin (2 : ℕ)) - (14 : ℕ)) [] at h2
        rw [hSing] at h2
        exact h2
      have h18Eq : x18 = x8 x17 (0 : Fin (2 : ℕ)) - (14 : ℕ) := List.mem_singleton.mp hMem
      have hGe0 := h9_0.1
      omega
    rcases hAO.1 (C.gates[x8 x17 (1 : Fin (2 : ℕ)) - (14 : ℕ)]'hk1Lt) (List.getElem_mem hk1Lt) with h1And | h1Or
    · have hEq1 : x8 x17 (1 : Fin (2 : ℕ)) = (14 : ℕ) + x19 := by
        have hNotOr : (C.gates[x8 x17 (1 : Fin (2 : ℕ)) - (14 : ℕ)]'hk1Lt).op ≠ PEqualNP.CircuitLowerBounds.GateOp.or := by
          rw [h1And]
          exact fun h => PEqualNP.CircuitLowerBounds.GateOp.noConfusion h
        have hSing := ((hOrInv C.gates).2 (x8 x17 (1 : Fin (2 : ℕ)) - (14 : ℕ)) hk1Lt).2 hNotOr
        have hMem : x19 ∈ [x8 x17 (1 : Fin (2 : ℕ)) - (14 : ℕ)] := by
          have h2 := h9_1.2
          change x19 ∈ (C.gates.foldl (PEqualNP.CleanedNonEdge.orStep (14 : ℕ)) []).getD (x8 x17 (1 : Fin (2 : ℕ)) - (14 : ℕ)) [] at h2
          rw [hSing] at h2
          exact h2
        have h19Eq : x19 = x8 x17 (1 : Fin (2 : ℕ)) - (14 : ℕ) := List.mem_singleton.mp hMem
        have hGe1 := h9_1.1
        omega
      exact hDirectAA C hSz hAO hNoSelf hFano40 hCone26 hNoSub' hRdr x17 x18 x19 ⟨hx17Lt, h7_17⟩ h4_17 hCone17' ⟨hx18Lt, h7_18⟩ ⟨hx19Lt, h7_19⟩ hNe h6_18 h6_19 hEq0 hEq1
    · exact hAnd0Or1 C hSz hAO hNoSelf hFano40 hCone26 hNoSub' hRdr x17 x18 x19 ⟨hx17Lt, h7_17⟩ h4_17 hCone17' hEq0 ⟨hk1Lt, by rw [hga1]; exact h1Or⟩ h6_1 ⟨hx18Lt, h7_18⟩ ⟨hx19Lt, h7_19⟩ hNe h6_18 h6_19 h9_1
  · exact hOr0 C hSz hAO hNoSelf hFano40 hCone26 hNoSub' hRdr x17 x18 x19 ⟨hx17Lt, h7_17⟩ h4_17 hCone17' ⟨hk0Lt, by rw [hga0]; exact h0Or⟩ h6_0 h6_1 ⟨hx18Lt, h7_18⟩ ⟨hx19Lt, h7_19⟩ hNe h6_18 h6_19 h9_0 h9_1
