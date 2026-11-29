import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8361_4
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.size ≤ (27 : ℕ) →
        x1.output + (1 : ℕ) = (14 : ℕ) + x1.size →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        PEqualNP.ReadTwo.isAnd x1 (x1.size - (1 : ℕ)) →
        (∀ x5 ∈ x1.gates, x5.inputs.Nodup) →
        (∀ (x6 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x6) = Bool.true ↔ ∃ (x7 : Fin (7 : ℕ)) (x8 : Fin (7 : ℕ)), (x7 = x8 ∨ x7 = x8 + (1 : Fin (7 : ℕ)) ∨ x7 = x8 + (3 : Fin (7 : ℕ))) ∧ x6 (Fin.castAdd (7 : ℕ) x7) = Bool.true ∧ x6 (Fin.natAdd (7 : ℕ) x8) = Bool.true) →
        have wv : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (w : ℕ) (a b : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 w (PEqualNP.EdgeOwnership.pairInput a b);
        have x10 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;
        have x11 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;
        have x12 : ℕ → Prop := fun (g : ℕ) => PEqualNP.ReadTwo.isAnd x1 g ∧ wv ((14 : ℕ) + g) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ wv ((14 : ℕ) + g) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧ wv ((14 : ℕ) + g) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false;
        have x13 : ℕ → Prop := fun (g : ℕ) => x12 g ∧ ∀ (d : Fin (2 : ℕ)), wv (x10 g d) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.true ∨ wv (x10 g d) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true;
        ∀ (x14 x15 x25 x26 : ℕ),
          x14 < x15 →
          x15 < x1.size - (1 : ℕ) →
          x25 < x14 →
          x26 < x15 →
          ¬x11 x14 x15 →
          ¬x11 x15 x14 →
          x11 x14 (x1.size - (1 : ℕ)) →
          x11 x15 (x1.size - (1 : ℕ)) →
          x12 x14 →
          x12 x15 →
          (∀ (d : Fin (2 : ℕ)), wv (x10 x14 d) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false) →
          (∀ (d : Fin (2 : ℕ)), wv (x10 x15 d) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false) →
          x25 ≠ x26 →
          ¬x11 x25 x26 →
          ¬x11 x26 x25 →
          x13 x25 →
          x13 x26 →
          x11 x25 x14 →
          x11 x26 x15 →
          False)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.size ≤ (27 : ℕ) →
        x1.output + (1 : ℕ) = (14 : ℕ) + x1.size →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        PEqualNP.ReadTwo.isOr x1 (x1.size - (1 : ℕ)) →
        (∀ x5 ∈ x1.gates, x5.inputs.Nodup) →
        (∀ (x6 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x6) = Bool.true ↔ ∃ (x7 : Fin (7 : ℕ)) (x8 : Fin (7 : ℕ)), (x7 = x8 ∨ x7 = x8 + (1 : Fin (7 : ℕ)) ∨ x7 = x8 + (3 : Fin (7 : ℕ))) ∧ x6 (Fin.castAdd (7 : ℕ) x7) = Bool.true ∧ x6 (Fin.natAdd (7 : ℕ) x8) = Bool.true) →
        have wv : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (w : ℕ) (a b : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 w (PEqualNP.EdgeOwnership.pairInput a b);
        have x10 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;
        have x11 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;
        have x12 : ℕ → Prop := fun (g : ℕ) => PEqualNP.ReadTwo.isAnd x1 g ∧ wv ((14 : ℕ) + g) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ wv ((14 : ℕ) + g) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧ wv ((14 : ℕ) + g) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false;
        have x13 : ℕ → Prop := fun (g : ℕ) => x12 g ∧ ∀ (d : Fin (2 : ℕ)), wv (x10 g d) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.true ∨ wv (x10 g d) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true;
        ∀ (x14 x15 x25 x26 : ℕ),
          x14 < x15 →
          x15 < x1.size - (1 : ℕ) →
          x25 < x14 →
          x26 < x15 →
          ¬x11 x14 x15 →
          ¬x11 x15 x14 →
          x11 x14 (x1.size - (1 : ℕ)) →
          x11 x15 (x1.size - (1 : ℕ)) →
          x12 x14 →
          x12 x15 →
          (∀ (d : Fin (2 : ℕ)), wv (x10 x14 d) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false) →
          (∀ (d : Fin (2 : ℕ)), wv (x10 x15 d) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false) →
          x25 ≠ x26 →
          ¬x11 x25 x26 →
          ¬x11 x26 x25 →
          x13 x25 →
          x13 x26 →
          x11 x25 x14 →
          x11 x26 x15 →
          False) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   x1.size ≤ (27 : ℕ) →     x1.output + (1 : ℕ) = (14 : ℕ) + x1.size →       PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →         (∀ x5 ∈ x1.gates, x5.inputs.Nodup) →           (∀ (x6 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x6) = Bool.true ↔ ∃ (x7 : Fin (7 : ℕ)) (x8 : Fin (7 : ℕ)), (x7 = x8 ∨ x7 = x8 + (1 : Fin (7 : ℕ)) ∨ x7 = x8 + (3 : Fin (7 : ℕ))) ∧ x6 (Fin.castAdd (7 : ℕ) x7) = Bool.true ∧ x6 (Fin.natAdd (7 : ℕ) x8) = Bool.true) →             have x7 : ℕ → Bool := fun (x7 : ℕ) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 x7 (PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)));             have x8 : ℕ → Bool := fun (x8 : ℕ) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 x8 (PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)));             have x9 : ℕ → Bool := fun (x9 : ℕ) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 x9 (PEqualNP.EdgeOwnership.pairInput (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)));             have x10 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;             have x11 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;             have x12 : ℕ → Prop := fun (x12 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x12).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ x7 ((14 : ℕ) + x12) = Bool.true ∧ x8 ((14 : ℕ) + x12) = Bool.false ∧ x9 ((14 : ℕ) + x12) = Bool.false;             have x13 : ℕ → Prop := fun (x13 : ℕ) => x12 x13 ∧ ∀ (x14 : Fin (2 : ℕ)), x8 (x10 x13 x14) = Bool.true ∨ x9 (x10 x13 x14) = Bool.true;             ∀ (x14 x15 : ℕ), x14 < x15 → ¬x11 x14 x15 → ¬x11 x15 x14 → x11 x14 (x1.size - (1 : ℕ)) → x11 x15 (x1.size - (1 : ℕ)) → x12 x14 → x12 x15 → (∀ (x23 : Fin (2 : ℕ)), x8 (x10 x14 x23) = Bool.false) → (∀ (x24 : Fin (2 : ℕ)), x9 (x10 x15 x24) = Bool.false) → (∃ (x25 : ℕ) (x26 : ℕ), x25 ≠ x26 ∧ ¬x11 x25 x26 ∧ ¬x11 x26 x25 ∧ x13 x25 ∧ x13 x26 ∧ x11 x25 x14 ∧ x11 x26 x15) → False := by
  intro C hSz hOut hAO hNodup hFano x7 x8 x9 x10 x11 x12 x13 x14 x15 hLt hNot12 hNot21 hIn14 hIn15 h12_14 h12_15 h14_8 h15_9 hEx
  rcases hEx with ⟨x25, x26, h25Neq26, hNot2526, hNot2625, ⟨h12_25, h25Opnd⟩, ⟨h12_26, h26Opnd⟩, h25_14, h26_15⟩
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
  have hPosSize : (0 : ℕ) < C.gates.length := by
    by_contra hZero
    have hZ : C.gates.length = (0 : ℕ) := by omega
    have hNil : (PEqualNP.EdgeOwnership.cones (14 : ℕ) C).getD (C.size - (1 : ℕ)) [] = [] :=
      List.getD_eq_default _ _ (by change (C.gates.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []).length ≤ C.size - (1 : ℕ); rw [(hConeInv C.gates).1, hZ]; omega)
    change x14 ∈ (PEqualNP.EdgeOwnership.cones (14 : ℕ) C).getD (C.size - (1 : ℕ)) [] at hIn14
    rw [hNil] at hIn14
    exact False.elim (List.not_mem_nil hIn14)
  have hLastLt : C.size - (1 : ℕ) < C.gates.length := by
    change C.gates.length - (1 : ℕ) < C.gates.length
    omega
  have hx15LtLast : x15 < C.size - (1 : ℕ) := (hConeInv C.gates).2 (C.size - (1 : ℕ)) hLastLt x15 hIn15
  have hx14Lt : x14 < C.gates.length := by omega
  have hx15Lt : x15 < C.gates.length := by omega
  have hx25Lt14 : x25 < x14 := (hConeInv C.gates).2 x14 hx14Lt x25 h25_14
  have hx26Lt15 : x26 < x15 := (hConeInv C.gates).2 x15 hx15Lt x26 h26_15
  have hx25Lt : x25 < C.gates.length := by omega
  have hx26Lt : x26 < C.gates.length := by omega
  have hgaLast : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.size - (1 : ℕ)) = C.gates[C.size - (1 : ℕ)]'hLastLt :=
    List.getD_eq_getElem _ _ hLastLt
  rcases hAO.1 (C.gates[C.size - (1 : ℕ)]'hLastLt) (List.getElem_mem hLastLt) with hLastAnd | hLastOr
  · exact hOutAnd C hSz hOut hAO ⟨hLastLt, by rw [hgaLast]; exact hLastAnd⟩ hNodup hFano
      x14 x15 x25 x26 hLt hx15LtLast hx25Lt14 hx26Lt15 hNot12 hNot21 hIn14 hIn15
      ⟨⟨hx14Lt, h12_14.1⟩, h12_14.2⟩ ⟨⟨hx15Lt, h12_15.1⟩, h12_15.2⟩
      h14_8 h15_9 h25Neq26 hNot2526 hNot2625
      ⟨⟨⟨hx25Lt, h12_25.1⟩, h12_25.2⟩, h25Opnd⟩ ⟨⟨⟨hx26Lt, h12_26.1⟩, h12_26.2⟩, h26Opnd⟩
      h25_14 h26_15
  · exact hOutOr C hSz hOut hAO ⟨hLastLt, by rw [hgaLast]; exact hLastOr⟩ hNodup hFano
      x14 x15 x25 x26 hLt hx15LtLast hx25Lt14 hx26Lt15 hNot12 hNot21 hIn14 hIn15
      ⟨⟨hx14Lt, h12_14.1⟩, h12_14.2⟩ ⟨⟨hx15Lt, h12_15.1⟩, h12_15.2⟩
      h14_8 h15_9 h25Neq26 hNot2526 hNot2625
      ⟨⟨⟨hx25Lt, h12_25.1⟩, h12_25.2⟩, h25Opnd⟩ ⟨⟨⟨hx26Lt, h12_26.1⟩, h12_26.2⟩, h26Opnd⟩
      h25_14 h26_15
