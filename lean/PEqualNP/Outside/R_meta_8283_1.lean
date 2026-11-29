import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8283_1
    (hDirect :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.size ≤ (27 : ℕ) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (14 : ℕ) ≤ x1.output ∧ x1.output < (14 : ℕ) + x1.size →
        (∀ x4 ∈ x1.gates, x4.inputs.Nodup) →
        (∀ (x5 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x5) = Bool.true ↔ ∃ (x6 : Fin (7 : ℕ)) (x7 : Fin (7 : ℕ)), (x6 = x7 ∨ x6 = x7 + (1 : Fin (7 : ℕ)) ∨ x6 = x7 + (3 : Fin (7 : ℕ))) ∧ x5 (Fin.castAdd (7 : ℕ) x6) = Bool.true ∧ x5 (Fin.natAdd (7 : ℕ) x7) = Bool.true) →
        have x6 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (w : ℕ) (a b : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 w (PEqualNP.EdgeOwnership.pairInput a b);
        have x8 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;
        have x9 : ℕ → Prop := fun (g : ℕ) => (14 : ℕ) + g = x1.output ∨ x8 g (x1.output - (14 : ℕ));
        have x10 : Fin (14 : ℕ) → ℕ → Prop := fun (u : Fin (14 : ℕ)) (g : ℕ) => PEqualNP.ReadTwo.isAnd x1 g ∧ x9 g ∧ x6 ((14 : ℕ) + g) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ ∀ (d : Fin (2 : ℕ)), x6 (PEqualNP.TopForm.opnd x1 g d) u u = Bool.false;
        ∀ (x11 x12 : ℕ),
          x11 ≠ x12 →
          ¬x8 x11 x12 →
          ¬x8 x12 x11 →
          x10 (0 : Fin (14 : ℕ)) x11 →
          x10 (7 : Fin (14 : ℕ)) x12 →
          x6 ((14 : ℕ) + x11) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true →
          ∀ (x20 : ℕ) (x21 : Fin (2 : ℕ)),
            PEqualNP.TopForm.opnd x1 x20 x21 = (14 : ℕ) + x11 →
            PEqualNP.ReadTwo.isAnd x1 x20 →
            x9 x20 →
            x6 (PEqualNP.TopForm.opnd x1 x20 ((1 : Fin (2 : ℕ)) - x21)) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false →
            x6 (PEqualNP.TopForm.opnd x1 x20 ((1 : Fin (2 : ℕ)) - x21)) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true →
            False)
    (hIndirect :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.size ≤ (27 : ℕ) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (14 : ℕ) ≤ x1.output ∧ x1.output < (14 : ℕ) + x1.size →
        (∀ x4 ∈ x1.gates, x4.inputs.Nodup) →
        (∀ (x5 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x5) = Bool.true ↔ ∃ (x6 : Fin (7 : ℕ)) (x7 : Fin (7 : ℕ)), (x6 = x7 ∨ x6 = x7 + (1 : Fin (7 : ℕ)) ∨ x6 = x7 + (3 : Fin (7 : ℕ))) ∧ x5 (Fin.castAdd (7 : ℕ) x6) = Bool.true ∧ x5 (Fin.natAdd (7 : ℕ) x7) = Bool.true) →
        have x6 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (w : ℕ) (a b : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 w (PEqualNP.EdgeOwnership.pairInput a b);
        have x8 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;
        have x9 : ℕ → Prop := fun (g : ℕ) => (14 : ℕ) + g = x1.output ∨ x8 g (x1.output - (14 : ℕ));
        have x10 : Fin (14 : ℕ) → ℕ → Prop := fun (u : Fin (14 : ℕ)) (g : ℕ) => PEqualNP.ReadTwo.isAnd x1 g ∧ x9 g ∧ x6 ((14 : ℕ) + g) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ ∀ (d : Fin (2 : ℕ)), x6 (PEqualNP.TopForm.opnd x1 g d) u u = Bool.false;
        ∀ (x11 x12 : ℕ),
          x11 ≠ x12 →
          ¬x8 x11 x12 →
          ¬x8 x12 x11 →
          x10 (0 : Fin (14 : ℕ)) x11 →
          x10 (7 : Fin (14 : ℕ)) x12 →
          x6 ((14 : ℕ) + x11) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true →
          ∀ (x19 x20 : ℕ) (x21 : Fin (2 : ℕ)),
            x8 x11 x19 →
            PEqualNP.TopForm.opnd x1 x20 x21 = (14 : ℕ) + x19 →
            PEqualNP.ReadTwo.isAnd x1 x20 →
            x9 x20 →
            x6 ((14 : ℕ) + x19) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true →
            x6 (PEqualNP.TopForm.opnd x1 x20 ((1 : Fin (2 : ℕ)) - x21)) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false →
            x6 (PEqualNP.TopForm.opnd x1 x20 ((1 : Fin (2 : ℕ)) - x21)) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true →
            False) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   x1.size ≤ (27 : ℕ) →     PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →       (∀ x4 ∈ x1.gates, x4.inputs.Nodup) →         (∀ (x5 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x5) = Bool.true ↔ ∃ (x6 : Fin (7 : ℕ)) (x7 : Fin (7 : ℕ)), (x6 = x7 ∨ x6 = x7 + (1 : Fin (7 : ℕ)) ∨ x6 = x7 + (3 : Fin (7 : ℕ))) ∧ x5 (Fin.castAdd (7 : ℕ) x6) = Bool.true ∧ x5 (Fin.natAdd (7 : ℕ) x7) = Bool.true) →           have x6 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (x6 : ℕ) (x7 x8 : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 x6 (PEqualNP.EdgeOwnership.pairInput x7 x8);           have x7 : ℕ → Prop := fun (x7 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x7).op = PEqualNP.CircuitLowerBounds.GateOp.and;           have x8 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;           have x9 : ℕ → Prop := fun (x9 : ℕ) => (14 : ℕ) + x9 = x1.output ∨ x8 x9 (x1.output - (14 : ℕ));           have x10 : Fin (14 : ℕ) → ℕ → Prop := fun (x10 : Fin (14 : ℕ)) (x11 : ℕ) => x7 x11 ∧ x9 x11 ∧ x6 ((14 : ℕ) + x11) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ ∀ (x12 : Fin (2 : ℕ)), x6 (PEqualNP.TopForm.opnd x1 x11 x12) x10 x10 = Bool.false;           ∀ (x11 x12 : ℕ), x11 ≠ x12 → ¬x8 x11 x12 → ¬x8 x12 x11 → x10 (0 : Fin (14 : ℕ)) x11 → x10 (7 : Fin (14 : ℕ)) x12 → x6 ((14 : ℕ) + x11) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true → ∀ (x19 x20 : ℕ) (x21 : Fin (2 : ℕ)), x19 = x11 ∨ x8 x11 x19 → PEqualNP.TopForm.opnd x1 x20 x21 = (14 : ℕ) + x19 → x7 x20 → x9 x20 → x6 ((14 : ℕ) + x19) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true → x6 (PEqualNP.TopForm.opnd x1 x20 ((1 : Fin (2 : ℕ)) - x21)) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false → x6 (PEqualNP.TopForm.opnd x1 x20 ((1 : Fin (2 : ℕ)) - x21)) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true → False := by
  intro C hSz hAO hNodup hFano x6 x7 x8 x9 x10 x11 x12 hNe hNot12 hNot21 hx11 hx12 hx11_77 x19 x20 x21 hCase hOpnd hx20And hx20Reach hx19_77 hOther77 hOther07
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
  have hEv0 : C.eval (List.ofFn p0) = Bool.true :=
    (hFano p0).mpr ⟨(0 : Fin (7 : ℕ)), (0 : Fin (7 : ℕ)), Or.inl rfl, by decide, by decide⟩
  have hEv1 : C.eval (List.ofFn p1) = Bool.true :=
    (hFano p1).mpr ⟨(1 : Fin (7 : ℕ)), (1 : Fin (7 : ℕ)), Or.inl rfl, by decide, by decide⟩
  have hOutLt : C.output < (14 : ℕ) + C.size := by
    by_contra hGe
    have hGe' : (14 : ℕ) + C.gates.length ≤ C.output := by
      change ¬ C.output < (14 : ℕ) + C.gates.length at hGe
      omega
    have hL : (C.gates.foldl step (List.ofFn p0)).length = (14 : ℕ) + C.gates.length := by
      rw [hLen, List.length_ofFn]
    have hDef : C.eval (List.ofFn p0) = Bool.false := by
      change (C.gates.foldl step (List.ofFn p0)).getD C.output false = false
      exact List.getD_eq_default _ _ (by omega)
    rw [hDef] at hEv0
    exact Bool.noConfusion hEv0
  have hOutGe : (14 : ℕ) ≤ C.output := by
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
    | nil =>
      refine ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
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
  have hReachLt : ∀ g : ℕ, x9 g → g < C.gates.length := by
    intro g hg
    rcases hg with hEq | hIn
    · change C.output < (14 : ℕ) + C.gates.length at hOutLt
      omega
    · have hOutSubLt : C.output - (14 : ℕ) < C.gates.length := by
        change C.output < (14 : ℕ) + C.gates.length at hOutLt
        omega
      have hgLt := (hConeInv C.gates).2 (C.output - (14 : ℕ)) hOutSubLt g hIn
      omega
  have hx11' : PEqualNP.ReadTwo.isAnd C x11 ∧ x9 x11 ∧ x6 ((14 : ℕ) + x11) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ ∀ (d : Fin (2 : ℕ)), x6 (PEqualNP.TopForm.opnd C x11 d) (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false :=
    ⟨⟨hReachLt x11 hx11.2.1, hx11.1⟩, hx11.2⟩
  have hx12' : PEqualNP.ReadTwo.isAnd C x12 ∧ x9 x12 ∧ x6 ((14 : ℕ) + x12) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ ∀ (d : Fin (2 : ℕ)), x6 (PEqualNP.TopForm.opnd C x12 d) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false :=
    ⟨⟨hReachLt x12 hx12.2.1, hx12.1⟩, hx12.2⟩
  have hx20And' : PEqualNP.ReadTwo.isAnd C x20 := ⟨hReachLt x20 hx20Reach, hx20And⟩
  rcases hCase with hEq | hInCone
  · rw [hEq] at hOpnd
    exact hDirect C hSz hAO ⟨hOutGe, hOutLt⟩ hNodup hFano x11 x12 hNe hNot12 hNot21 hx11' hx12' hx11_77 x20 x21 hOpnd hx20And' hx20Reach hOther77 hOther07
  · exact hIndirect C hSz hAO ⟨hOutGe, hOutLt⟩ hNodup hFano x11 x12 hNe hNot12 hNot21 hx11' hx12' hx11_77 x19 x20 x21 hInCone hOpnd hx20And' hx20Reach hx19_77 hOther77 hOther07
