import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8067_4
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (k : ℕ),
        have x2 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (x2 : ℕ) (x3 x4 : Fin (14 : ℕ)) => PEqualNP.ReadTwo.wval x1 (PEqualNP.EdgeOwnership.pairInput x3 x4) x2;
        have x3 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;
        have x4 : ℕ → Prop := PEqualNP.ReadTwo.isAnd x1;
        have x5 : ℕ → ℕ → Prop := fun (x5 x6 : ℕ) => (14 : ℕ) + x6 = x5 ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x6 (x5 - (14 : ℕ));
        have x6 : ℕ → Prop := fun (x6 : ℕ) => x2 x6 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧ x2 x6 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false;
        have x7 : ℕ → Prop := fun (x7 : ℕ) => x4 x7 ∧ x6 ((14 : ℕ) + x7) ∧ ∃ (x8 : Fin (2 : ℕ)), x2 (x3 x7 x8) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.true ∧ x2 (x3 x7 ((1 : Fin (2 : ℕ)) - x8)) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true;
        x1.size ≤ (27 : ℕ) →
        x1.output = (14 : ℕ) + k →
        x4 k →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (∀ x10 ∈ x1.gates, x10.inputs.Nodup) →
        ∀ (x11 : ℕ),
          x4 x11 →
          x5 x1.output x11 →
          x2 ((14 : ℕ) + x11) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true →
          (∀ (x15 : Fin (2 : ℕ)), x6 (x3 x11 x15)) →
          (have x16 : Fin (2 : ℕ) → (Fin (14 : ℕ) → Bool) → Bool := fun (x16 : Fin (2 : ℕ)) => PEqualNP.MetaComplexity.circuitFun (14 : ℕ) (PEqualNP.CircuitMoves.eraseGate (14 : ℕ) x1 x11 (x3 x11 x16));
            (fun (x17 : Fin (14 : ℕ) → Bool) => x16 (0 : Fin (2 : ℕ)) x17 && x16 (1 : Fin (2 : ℕ)) x17) = PEqualNP.ReadTwo.fpl (7 : ℕ) fun (x17 x18 : Fin (7 : ℕ)) => x17 ∈ PEqualNP.CircuitLowerBounds.fanoLines x18) →
          (∀ (x17 : Fin (2 : ℕ)), ∃ (x18 : ℕ), x5 (x3 x11 x17) x18 ∧ x7 x18) →
          ∃ (x18 : ℕ), x7 x18 ∧ x5 (x3 x11 (0 : Fin (2 : ℕ))) x18 ∧ x5 (x3 x11 (1 : Fin (2 : ℕ))) x18)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (k : ℕ),
        have x2 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (x2 : ℕ) (x3 x4 : Fin (14 : ℕ)) => PEqualNP.ReadTwo.wval x1 (PEqualNP.EdgeOwnership.pairInput x3 x4) x2;
        have x3 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;
        have x4 : ℕ → Prop := PEqualNP.ReadTwo.isAnd x1;
        have x5 : ℕ → ℕ → Prop := fun (x5 x6 : ℕ) => (14 : ℕ) + x6 = x5 ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x6 (x5 - (14 : ℕ));
        have x6 : ℕ → Prop := fun (x6 : ℕ) => x2 x6 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧ x2 x6 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false;
        have x7 : ℕ → Prop := fun (x7 : ℕ) => x4 x7 ∧ x6 ((14 : ℕ) + x7) ∧ ∃ (x8 : Fin (2 : ℕ)), x2 (x3 x7 x8) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.true ∧ x2 (x3 x7 ((1 : Fin (2 : ℕ)) - x8)) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true;
        x1.size ≤ (27 : ℕ) →
        x1.output = (14 : ℕ) + k →
        PEqualNP.ReadTwo.isOr x1 k →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (∀ x10 ∈ x1.gates, x10.inputs.Nodup) →
        ∀ (x11 : ℕ),
          x4 x11 →
          x11 < k ∧ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x11 k →
          x2 ((14 : ℕ) + x11) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true →
          (∀ (x15 : Fin (2 : ℕ)), x6 (x3 x11 x15)) →
          (have x16 : Fin (2 : ℕ) → (Fin (14 : ℕ) → Bool) → Bool := fun (x16 : Fin (2 : ℕ)) => PEqualNP.MetaComplexity.circuitFun (14 : ℕ) (PEqualNP.CircuitMoves.eraseGate (14 : ℕ) x1 x11 (x3 x11 x16));
            (fun (x17 : Fin (14 : ℕ) → Bool) => x16 (0 : Fin (2 : ℕ)) x17 && x16 (1 : Fin (2 : ℕ)) x17) = PEqualNP.ReadTwo.fpl (7 : ℕ) fun (x17 x18 : Fin (7 : ℕ)) => x17 ∈ PEqualNP.CircuitLowerBounds.fanoLines x18) →
          (∀ (x17 : Fin (2 : ℕ)), ∃ (x18 : ℕ), x5 (x3 x11 x17) x18 ∧ x7 x18) →
          ∃ (x18 : ℕ), x7 x18 ∧ x5 (x3 x11 (0 : Fin (2 : ℕ))) x18 ∧ x5 (x3 x11 (1 : Fin (2 : ℕ))) x18) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   have x2 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (x2 : ℕ) (x3 x4 : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 x2 (PEqualNP.EdgeOwnership.pairInput x3 x4);   have x3 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;   have x4 : ℕ → Prop := fun (x4 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x4).op = PEqualNP.CircuitLowerBounds.GateOp.and;   have x5 : ℕ → ℕ → Prop := fun (x5 x6 : ℕ) => (14 : ℕ) + x6 = x5 ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x6 (x5 - (14 : ℕ));   have x6 : ℕ → Prop := fun (x6 : ℕ) => x2 x6 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧ x2 x6 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false;   have x7 : ℕ → Prop := fun (x7 : ℕ) => x4 x7 ∧ x6 ((14 : ℕ) + x7) ∧ ∃ (x8 : Fin (2 : ℕ)), x2 (x3 x7 x8) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.true ∧ x2 (x3 x7 ((1 : Fin (2 : ℕ)) - x8)) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true;   x1.size ≤ (27 : ℕ) →     PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →       (∀ x10 ∈ x1.gates, x10.inputs.Nodup) →         ∀ (x11 : ℕ),           x4 x11 →             x5 x1.output x11 →               x2 ((14 : ℕ) + x11) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true →                 (∀ (x15 : Fin (2 : ℕ)), x6 (x3 x11 x15)) →                   (have x16 : Fin (2 : ℕ) → (Fin (14 : ℕ) → Bool) → Bool := fun (x16 : Fin (2 : ℕ)) => PEqualNP.MetaComplexity.circuitFun (14 : ℕ) (PEqualNP.CircuitMoves.eraseGate (14 : ℕ) x1 x11 (x3 x11 x16));                     (fun (x17 : Fin (14 : ℕ) → Bool) => x16 (0 : Fin (2 : ℕ)) x17 && x16 (1 : Fin (2 : ℕ)) x17) = PEqualNP.ReadTwo.fpl (7 : ℕ) fun (x17 x18 : Fin (7 : ℕ)) => x17 ∈ PEqualNP.CircuitLowerBounds.fanoLines x18) →                     (∀ (x17 : Fin (2 : ℕ)), ∃ (x18 : ℕ), x5 (x3 x11 x17) x18 ∧ x7 x18) → ∃ (x18 : ℕ), (x5 (x3 x11 (0 : Fin (2 : ℕ))) x18 ∧ x7 x18) ∧ x5 (x3 x11 (1 : Fin (2 : ℕ))) x18 ∧ x7 x18 := by
  intro C x2 x3 x4 x5 x6 x7 hSz hAO hNd x11 hA11 h5Out hVal11 h6In hErase hEx
  have hConeLen : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (cs : List (List ℕ)),
      (gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) cs).length = cs.length + gs.length := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro cs; rw [List.foldl_nil, List.length_nil, Nat.add_zero]
    | append_singleton gs g ih =>
      intro cs
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((gs.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) cs) ++ [_]).length = cs.length + (gs ++ [g]).length
      rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton, ih cs]
      omega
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
  have hToIsAnd : ∀ j : ℕ, x4 j → PEqualNP.ReadTwo.isAnd C j := by
    intro j hj
    refine ⟨?_, hj⟩
    by_contra hge
    have hge : C.gates.length ≤ j := Nat.le_of_not_lt hge
    have hdef : PEqualNP.MetaComplexity.NestedCover.gateAt C j = { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [] } :=
      List.getD_eq_default C.gates _ hge
    have hj' : (PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = PEqualNP.CircuitLowerBounds.GateOp.and := hj
    rw [hdef] at hj'
    exact PEqualNP.CircuitLowerBounds.GateOp.noConfusion hj'
  have hA11' : PEqualNP.ReadTwo.isAnd C x11 := hToIsAnd x11 hA11
  have hOutBounds : (14 : ℕ) ≤ C.output ∧ C.output < (14 : ℕ) + C.size := by
    rcases h5Out with hEq | hIn
    · have h11Lt : x11 < C.size := hA11'.1
      omega
    · have hLt : x11 < C.output - (14 : ℕ) :=
        hConeInv C.gates [] (fun _ _ h => False.elim (List.not_mem_nil h)) (C.output - (14 : ℕ)) x11 hIn
      have hSubLt : C.output - (14 : ℕ) < C.size := by
        by_contra hge
        have hge : C.gates.length ≤ C.output - (14 : ℕ) := Nat.le_of_not_lt hge
        have hCL : (PEqualNP.EdgeOwnership.cones (14 : ℕ) C).length = C.gates.length := by
          change (C.gates.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []).length = C.gates.length
          rw [hConeLen, List.length_nil, Nat.zero_add]
        have hDef : (PEqualNP.EdgeOwnership.cones (14 : ℕ) C).getD (C.output - (14 : ℕ)) [] = [] :=
          List.getD_eq_default _ _ (by omega)
        change x11 ∈ (PEqualNP.EdgeOwnership.cones (14 : ℕ) C).getD (C.output - (14 : ℕ)) [] at hIn
        rw [hDef] at hIn
        exact List.not_mem_nil hIn
      omega
  have hkLt : C.output - (14 : ℕ) < C.gates.length := by
    have hOutLt : C.output < (14 : ℕ) + C.gates.length := hOutBounds.2
    omega
  have hgaOut : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (14 : ℕ)) = C.gates[C.output - (14 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  have hEx' : ∀ (x17 : Fin (2 : ℕ)), ∃ (x18 : ℕ), x5 (x3 x11 x17) x18 ∧ PEqualNP.ReadTwo.isAnd C x18 ∧ x6 ((14 : ℕ) + x18) ∧ ∃ (x8 : Fin (2 : ℕ)), x2 (x3 x18 x8) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.true ∧ x2 (x3 x18 ((1 : Fin (2 : ℕ)) - x8)) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true := by
    intro b
    rcases hEx b with ⟨g, hg5, hg7⟩
    exact ⟨g, hg5, hToIsAnd g hg7.1, hg7.2⟩
  rcases hAO.1 (C.gates[C.output - (14 : ℕ)]'hkLt) (List.getElem_mem hkLt) with hAnd | hOr
  · rcases hOutAnd C (C.output - (14 : ℕ)) hSz (by omega) ⟨hkLt, by rw [hgaOut]; exact hAnd⟩ hAO hNd x11 hA11' h5Out hVal11 h6In hErase hEx' with ⟨g, ⟨hga, hgb⟩, hg0, hg1⟩
    exact ⟨g, ⟨hg0, hga.2, hgb⟩, ⟨hg1, hga.2, hgb⟩⟩
  · have hInOut : PEqualNP.EdgeOwnership.InCone (14 : ℕ) C x11 (C.output - (14 : ℕ)) := by
      rcases h5Out with hEq | hIn
      · have h11Eq : x11 = C.output - (14 : ℕ) := by omega
        rw [h11Eq] at hA11
        have hA11'' : (PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (14 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and := hA11
        rw [hgaOut, hOr] at hA11''
        exact PEqualNP.CircuitLowerBounds.GateOp.noConfusion hA11''
      · exact hIn
    have h11LtOut : x11 < C.output - (14 : ℕ) :=
      hConeInv C.gates [] (fun _ _ h => False.elim (List.not_mem_nil h)) (C.output - (14 : ℕ)) x11 hInOut
    rcases hOutOr C (C.output - (14 : ℕ)) hSz (by omega) ⟨hkLt, by rw [hgaOut]; exact hOr⟩ hAO hNd x11 hA11' ⟨h11LtOut, hInOut⟩ hVal11 h6In hErase hEx' with ⟨g, ⟨hga, hgb⟩, hg0, hg1⟩
    exact ⟨g, ⟨hg0, hga.2, hgb⟩, ⟨hg1, hga.2, hgb⟩⟩
