import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_9201_1
    (hSame :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        have x2 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (w : ℕ) (a b : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 w (PEqualNP.EdgeOwnership.pairInput a b);
        have x3 : ℕ → ℕ → Prop := fun (w g : ℕ) => x2 w (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ x2 w (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧ x2 w (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false ∧ ((14 : ℕ) + g = w ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 g (w - (14 : ℕ))) ∧ PEqualNP.ReadTwo.isAnd x1 g ∧ x2 ((14 : ℕ) + g) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧ x2 ((14 : ℕ) + g) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false ∧ ∃ (d : Fin (2 : ℕ)), x2 (PEqualNP.TopForm.opnd x1 g d) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.true ∧ x2 (PEqualNP.TopForm.opnd x1 g ((1 : Fin (2 : ℕ)) - d)) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true;
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (15 : ℕ) ≤ x1.output ∧ x1.output < (14 : ℕ) + x1.size →
        (∀ i < x1.gates.length, (PEqualNP.MetaComplexity.NestedCover.gateAt x1 i).inputs.Nodup) →
        (PEqualNP.MetaComplexity.circuitFun (14 : ℕ) x1 = fun (f : Fin (14 : ℕ) → Bool) => Decidable.decide (∃ (a b : Fin (7 : ℕ)), a ∈ PEqualNP.CircuitLowerBounds.fanoLines b ∧ f (Fin.castAdd (7 : ℕ) a) = Bool.true ∧ f (Fin.natAdd (7 : ℕ) b) = Bool.true)) →
        ∀ (x7 x10 : ℕ),
          PEqualNP.ReadTwo.isAnd x1 x7 →
          PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x7 (x1.output - (14 : ℕ)) →
          x3 (PEqualNP.TopForm.opnd x1 x7 (0 : Fin (2 : ℕ))) x10 →
          x3 (PEqualNP.TopForm.opnd x1 x7 (1 : Fin (2 : ℕ))) x10 →
          (28 : ℕ) ≤ x1.size)
    (hDiff :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        have x2 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (w : ℕ) (a b : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 w (PEqualNP.EdgeOwnership.pairInput a b);
        have x3 : ℕ → ℕ → Prop := fun (w g : ℕ) => x2 w (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ x2 w (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧ x2 w (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false ∧ ((14 : ℕ) + g = w ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 g (w - (14 : ℕ))) ∧ PEqualNP.ReadTwo.isAnd x1 g ∧ x2 ((14 : ℕ) + g) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧ x2 ((14 : ℕ) + g) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false ∧ ∃ (d : Fin (2 : ℕ)), x2 (PEqualNP.TopForm.opnd x1 g d) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.true ∧ x2 (PEqualNP.TopForm.opnd x1 g ((1 : Fin (2 : ℕ)) - d)) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true;
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (15 : ℕ) ≤ x1.output ∧ x1.output < (14 : ℕ) + x1.size →
        (∀ i < x1.gates.length, (PEqualNP.MetaComplexity.NestedCover.gateAt x1 i).inputs.Nodup) →
        (PEqualNP.MetaComplexity.circuitFun (14 : ℕ) x1 = fun (f : Fin (14 : ℕ) → Bool) => Decidable.decide (∃ (a b : Fin (7 : ℕ)), a ∈ PEqualNP.CircuitLowerBounds.fanoLines b ∧ f (Fin.castAdd (7 : ℕ) a) = Bool.true ∧ f (Fin.natAdd (7 : ℕ) b) = Bool.true)) →
        ∀ (x7 x10 x11 : ℕ),
          PEqualNP.ReadTwo.isAnd x1 x7 →
          PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x7 (x1.output - (14 : ℕ)) →
          x10 ≠ x11 →
          x3 (PEqualNP.TopForm.opnd x1 x7 (0 : Fin (2 : ℕ))) x10 →
          x3 (PEqualNP.TopForm.opnd x1 x7 (1 : Fin (2 : ℕ))) x11 →
          (28 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   have x2 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (x2 : ℕ) (x3 x4 : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 x2 (PEqualNP.EdgeOwnership.pairInput x3 x4);   have x3 : ℕ → ℕ → Prop := fun (x3 x4 : ℕ) => x2 x3 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ x2 x3 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧ x2 x3 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false ∧ ((14 : ℕ) + x4 = x3 ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x4 (x3 - (14 : ℕ))) ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x4).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ x2 ((14 : ℕ) + x4) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧ x2 ((14 : ℕ) + x4) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false ∧ ∃ (x5 : Fin (2 : ℕ)), x2 (PEqualNP.TopForm.opnd x1 x4 x5) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.true ∧ x2 (PEqualNP.TopForm.opnd x1 x4 ((1 : Fin (2 : ℕ)) - x5)) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true;   PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 → (∀ x5 < x1.gates.length, (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x5).inputs.Nodup) → (PEqualNP.MetaComplexity.circuitFun (14 : ℕ) x1 = fun (x6 : Fin (14 : ℕ) → Bool) => Decidable.decide (∃ (x7 : Fin (7 : ℕ)) (x8 : Fin (7 : ℕ)), x7 ∈ PEqualNP.CircuitLowerBounds.fanoLines x8 ∧ x6 (Fin.castAdd (7 : ℕ) x7) = Bool.true ∧ x6 (Fin.natAdd (7 : ℕ) x8) = Bool.true)) → ∀ (x7 : ℕ), (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x7).op = PEqualNP.CircuitLowerBounds.GateOp.and → PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x7 (x1.output - (14 : ℕ)) → (∃ (x10 : ℕ) (x11 : ℕ), x3 (PEqualNP.TopForm.opnd x1 x7 (0 : Fin (2 : ℕ))) x10 ∧ x3 (PEqualNP.TopForm.opnd x1 x7 (1 : Fin (2 : ℕ))) x11) → (28 : ℕ) ≤ x1.size := by
  intro C x2 x3 hAO hNodup hFun x7 h7And h7Cone hEx
  rcases hEx with ⟨x10, x11, h10, h11⟩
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
  let p0 : Fin (14 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))
  let p1 : Fin (14 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput (1 : Fin (14 : ℕ)) (8 : Fin (14 : ℕ))
  have hEv0 : C.eval (List.ofFn p0) = Bool.true := by
    have h := congrFun hFun p0
    change C.eval (List.ofFn p0) = _ at h
    rw [h]
    exact decide_eq_true ⟨(0 : Fin (7 : ℕ)), (0 : Fin (7 : ℕ)), by decide, by decide, by decide⟩
  have hEv1 : C.eval (List.ofFn p1) = Bool.true := by
    have h := congrFun hFun p1
    change C.eval (List.ofFn p1) = _ at h
    rw [h]
    exact decide_eq_true ⟨(1 : Fin (7 : ℕ)), (1 : Fin (7 : ℕ)), by decide, by decide, by decide⟩
  have hOutGe14 : (14 : ℕ) ≤ C.output := by
    by_contra hLt
    have hw14 : C.output < (14 : ℕ) := Nat.lt_of_not_ge hLt
    have h0 : (List.ofFn p0).getD C.output false = true := by
      have hP := hPref C.gates (List.ofFn p0) C.output (by rw [List.length_ofFn]; exact hw14)
      rw [← hP]
      exact hEv0
    have h1 : (List.ofFn p1).getD C.output false = true := by
      have hP := hPref C.gates (List.ofFn p1) C.output (by rw [List.length_ofFn]; exact hw14)
      rw [← hP]
      exact hEv1
    have hDisj : ∀ w : Fin (14 : ℕ), !((List.ofFn p0).getD w.val Bool.false && (List.ofFn p1).getD w.val Bool.false) = Bool.true := by
      decide
    have hd := hDisj ⟨C.output, hw14⟩
    rw [h0, h1] at hd
    exact Bool.noConfusion hd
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
  have hConeBounds : ∀ (a b : ℕ), PEqualNP.EdgeOwnership.InCone (14 : ℕ) C a b → a < b ∧ b < C.gates.length := by
    intro a b hab
    by_cases hbLt : b < C.gates.length
    · exact ⟨(hConeInv C.gates).2 b hbLt a hab, hbLt⟩
    · have hNil : (PEqualNP.EdgeOwnership.cones (14 : ℕ) C).getD b [] = [] :=
        List.getD_eq_default _ _ (by change (C.gates.foldl (PEqualNP.EdgeOwnership.coneStep (14 : ℕ)) []).length ≤ b; rw [(hConeInv C.gates).1]; omega)
      change a ∈ (PEqualNP.EdgeOwnership.cones (14 : ℕ) C).getD b [] at hab
      rw [hNil] at hab
      exact False.elim (List.not_mem_nil hab)
  have h7B := hConeBounds x7 (C.output - (14 : ℕ)) h7Cone
  have hOutB : (15 : ℕ) ≤ C.output ∧ C.output < (14 : ℕ) + C.size := by
    change (15 : ℕ) ≤ C.output ∧ C.output < (14 : ℕ) + C.gates.length
    omega
  have h7Lt : x7 < C.gates.length := lt_trans h7B.1 h7B.2
  have hOpndLt : ∀ d : Fin (2 : ℕ), PEqualNP.TopForm.opnd C x7 d < (14 : ℕ) + x7 := by
    intro d
    have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C x7 = C.gates[x7]'h7Lt :=
      List.getD_eq_getElem _ _ h7Lt
    have hLen2 : (PEqualNP.MetaComplexity.NestedCover.gateAt C x7).inputs.length = (2 : ℕ) := by
      rw [hga]
      exact hAO.2.2 (C.gates[x7]'h7Lt) (List.getElem_mem h7Lt)
    have hMem : PEqualNP.TopForm.opnd C x7 d ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C x7).inputs := by
      change (PEqualNP.MetaComplexity.NestedCover.gateAt C x7).inputs.getD d.val (0 : ℕ) ∈ _
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem (by omega)
    exact hAO.2.1 x7 h7Lt _ hMem
  have hLift : ∀ (d : Fin (2 : ℕ)) (g : ℕ), x3 (PEqualNP.TopForm.opnd C x7 d) g →
      x2 (PEqualNP.TopForm.opnd C x7 d) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧
      x2 (PEqualNP.TopForm.opnd C x7 d) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧
      x2 (PEqualNP.TopForm.opnd C x7 d) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false ∧
      ((14 : ℕ) + g = PEqualNP.TopForm.opnd C x7 d ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) C g (PEqualNP.TopForm.opnd C x7 d - (14 : ℕ))) ∧
      PEqualNP.ReadTwo.isAnd C g ∧
      x2 ((14 : ℕ) + g) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false ∧
      x2 ((14 : ℕ) + g) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false ∧
      ∃ (e : Fin (2 : ℕ)), x2 (PEqualNP.TopForm.opnd C g e) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.true ∧
        x2 (PEqualNP.TopForm.opnd C g ((1 : Fin (2 : ℕ)) - e)) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true := by
    intro d g hg
    have hgLt : g < C.gates.length := by
      rcases hg.2.2.2.1 with hEq | hIn
      · have := hOpndLt d
        omega
      · exact lt_trans (hConeBounds g _ hIn).1 (hConeBounds g _ hIn).2
    exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, ⟨hgLt, hg.2.2.2.2.1⟩, hg.2.2.2.2.2⟩
  have h10' := hLift (0 : Fin (2 : ℕ)) x10 h10
  have h11' := hLift (1 : Fin (2 : ℕ)) x11 h11
  by_cases hEq : x10 = x11
  · rw [← hEq] at h11'
    exact hSame C hAO hOutB hNodup hFun x7 x10 ⟨h7Lt, h7And⟩ h7Cone h10' h11'
  · exact hDiff C hAO hOutB hNodup hFun x7 x10 x11 ⟨h7Lt, h7And⟩ h7Cone hEq h10' h11'
