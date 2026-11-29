import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8281_4
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.size ≤ (27 : ℕ) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (14 : ℕ) ≤ x1.output ∧ x1.output < (14 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isAnd x1 (x1.output - (14 : ℕ)) →
        (∀ x4 ∈ x1.gates, x4.inputs.Nodup) →
        (∀ (x5 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x5) = Bool.true ↔ ∃ (x6 : Fin (7 : ℕ)) (x7 : Fin (7 : ℕ)), (x6 = x7 ∨ x6 = x7 + (1 : Fin (7 : ℕ)) ∨ x6 = x7 + (3 : Fin (7 : ℕ))) ∧ x5 (Fin.castAdd (7 : ℕ) x6) = Bool.true ∧ x5 (Fin.natAdd (7 : ℕ) x7) = Bool.true) →
        have z : Fin (14 : ℕ) := (0 : Fin (14 : ℕ));
        have s : Fin (14 : ℕ) := (7 : Fin (14 : ℕ));
        have op : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;
        have x6 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (w : ℕ) (a b : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 w (PEqualNP.EdgeOwnership.pairInput a b);
        have x8 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;
        have x9 : ℕ → Prop := fun (g : ℕ) => (14 : ℕ) + g = x1.output ∨ x8 g (x1.output - (14 : ℕ));
        have x10 : Fin (14 : ℕ) → ℕ → Prop := fun (a : Fin (14 : ℕ)) (g : ℕ) => PEqualNP.ReadTwo.isAnd x1 g ∧ x9 g ∧ x6 ((14 : ℕ) + g) z s = Bool.true ∧ ∀ (d : Fin (2 : ℕ)), x6 (op g d) a a = Bool.false;
        ∀ (x11 x12 x19 x20 x29 : ℕ) (x21 : Fin (2 : ℕ)),
          x11 ≠ x12 →
          ¬x8 x11 x12 →
          ¬x8 x12 x11 →
          x10 z x11 →
          x10 s x12 →
          x6 ((14 : ℕ) + x11) s s = Bool.true →
          (x19 = x11 ∨ x8 x11 x19) →
          op x20 x21 = (14 : ℕ) + x19 →
          PEqualNP.ReadTwo.isAnd x1 x20 →
          x9 x20 →
          x6 ((14 : ℕ) + x19) s s = Bool.true →
          x6 (op x20 ((1 : Fin (2 : ℕ)) - x21)) s s = Bool.false →
          x6 (op x20 ((1 : Fin (2 : ℕ)) - x21)) z s = Bool.false →
          x8 x20 x29 →
          x8 x29 (x1.output - (14 : ℕ)) →
          PEqualNP.ReadTwo.isOr x1 x29 →
          x6 ((14 : ℕ) + x29) z s = Bool.true →
          False)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.size ≤ (27 : ℕ) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (14 : ℕ) ≤ x1.output ∧ x1.output < (14 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isOr x1 (x1.output - (14 : ℕ)) →
        (∀ x4 ∈ x1.gates, x4.inputs.Nodup) →
        (∀ (x5 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x5) = Bool.true ↔ ∃ (x6 : Fin (7 : ℕ)) (x7 : Fin (7 : ℕ)), (x6 = x7 ∨ x6 = x7 + (1 : Fin (7 : ℕ)) ∨ x6 = x7 + (3 : Fin (7 : ℕ))) ∧ x5 (Fin.castAdd (7 : ℕ) x6) = Bool.true ∧ x5 (Fin.natAdd (7 : ℕ) x7) = Bool.true) →
        have z : Fin (14 : ℕ) := (0 : Fin (14 : ℕ));
        have s : Fin (14 : ℕ) := (7 : Fin (14 : ℕ));
        have op : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;
        have x6 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (w : ℕ) (a b : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 w (PEqualNP.EdgeOwnership.pairInput a b);
        have x8 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;
        have x9 : ℕ → Prop := fun (g : ℕ) => (14 : ℕ) + g = x1.output ∨ x8 g (x1.output - (14 : ℕ));
        have x10 : Fin (14 : ℕ) → ℕ → Prop := fun (a : Fin (14 : ℕ)) (g : ℕ) => PEqualNP.ReadTwo.isAnd x1 g ∧ x9 g ∧ x6 ((14 : ℕ) + g) z s = Bool.true ∧ ∀ (d : Fin (2 : ℕ)), x6 (op g d) a a = Bool.false;
        ∀ (x11 x12 x19 x20 x29 : ℕ) (x21 : Fin (2 : ℕ)),
          x11 ≠ x12 →
          ¬x8 x11 x12 →
          ¬x8 x12 x11 →
          x10 z x11 →
          x10 s x12 →
          x6 ((14 : ℕ) + x11) s s = Bool.true →
          (x19 = x11 ∨ x8 x11 x19) →
          op x20 x21 = (14 : ℕ) + x19 →
          PEqualNP.ReadTwo.isAnd x1 x20 →
          x9 x20 →
          x6 ((14 : ℕ) + x19) s s = Bool.true →
          x6 (op x20 ((1 : Fin (2 : ℕ)) - x21)) s s = Bool.false →
          x6 (op x20 ((1 : Fin (2 : ℕ)) - x21)) z s = Bool.false →
          x8 x20 x29 →
          x9 x29 →
          PEqualNP.ReadTwo.isOr x1 x29 →
          x6 ((14 : ℕ) + x29) z s = Bool.true →
          False) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   x1.size ≤ (27 : ℕ) →     PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →       (∀ x4 ∈ x1.gates, x4.inputs.Nodup) →         (∀ (x5 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x5) = Bool.true ↔ ∃ (x6 : Fin (7 : ℕ)) (x7 : Fin (7 : ℕ)), (x6 = x7 ∨ x6 = x7 + (1 : Fin (7 : ℕ)) ∨ x6 = x7 + (3 : Fin (7 : ℕ))) ∧ x5 (Fin.castAdd (7 : ℕ) x6) = Bool.true ∧ x5 (Fin.natAdd (7 : ℕ) x7) = Bool.true) →           have x6 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (x6 : ℕ) (x7 x8 : Fin (14 : ℕ)) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 x6 (PEqualNP.EdgeOwnership.pairInput x7 x8);           have x7 : ℕ → Prop := fun (x7 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x7).op = PEqualNP.CircuitLowerBounds.GateOp.and;           have x8 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;           have x9 : ℕ → Prop := fun (x9 : ℕ) => (14 : ℕ) + x9 = x1.output ∨ x8 x9 (x1.output - (14 : ℕ));           have x10 : Fin (14 : ℕ) → ℕ → Prop := fun (x10 : Fin (14 : ℕ)) (x11 : ℕ) => x7 x11 ∧ x9 x11 ∧ x6 ((14 : ℕ) + x11) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ ∀ (x12 : Fin (2 : ℕ)), x6 (PEqualNP.TopForm.opnd x1 x11 x12) x10 x10 = Bool.false;           ∀ (x11 x12 : ℕ), x11 ≠ x12 → ¬x8 x11 x12 → ¬x8 x12 x11 → x10 (0 : Fin (14 : ℕ)) x11 → x10 (7 : Fin (14 : ℕ)) x12 → x6 ((14 : ℕ) + x11) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true → ∀ (x19 x20 : ℕ) (x21 : Fin (2 : ℕ)), x19 = x11 ∨ x8 x11 x19 → PEqualNP.TopForm.opnd x1 x20 x21 = (14 : ℕ) + x19 → x7 x20 → x9 x20 → x6 ((14 : ℕ) + x19) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true → x6 (PEqualNP.TopForm.opnd x1 x20 ((1 : Fin (2 : ℕ)) - x21)) (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false → x6 (PEqualNP.TopForm.opnd x1 x20 ((1 : Fin (2 : ℕ)) - x21)) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false → (∃ (x29 : ℕ), x8 x20 x29 ∧ x9 x29 ∧ ¬x7 x29 ∧ x6 ((14 : ℕ) + x29) (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true) → False := by
  intro C hSz hAO hNodup hFano x6 x7 x8 x9 x10 x11 x12 h11Ne12 hNot12 hNot21 h10_11 h10_12 h11_77 x19 x20 x21 h19Or hOpnd20 h7_20 h9_20 h19_77 hOther77 hOther07 hEx29
  rcases hEx29 with ⟨x29, h20_29, h9_29, hNot7_29, h29_07⟩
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
  let p0 : Fin (14 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))
  let p1 : Fin (14 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput (1 : Fin (14 : ℕ)) (8 : Fin (14 : ℕ))
  have hEv0 : C.eval (List.ofFn p0) = Bool.true := (hFano p0).mpr ⟨(0 : Fin (7 : ℕ)), (0 : Fin (7 : ℕ)), Or.inl rfl, by decide, by decide⟩
  have hEv1 : C.eval (List.ofFn p1) = Bool.true := (hFano p1).mpr ⟨(1 : Fin (7 : ℕ)), (1 : Fin (7 : ℕ)), Or.inl rfl, by decide, by decide⟩
  have hOutLt : C.output < (14 : ℕ) + C.size := by
    by_contra hGe
    have hL : (C.gates.foldl step (List.ofFn p0)).length = (14 : ℕ) + C.gates.length := by rw [hLen, List.length_ofFn]
    have hDef : (C.gates.foldl step (List.ofFn p0)).getD C.output false = false :=
      List.getD_eq_default _ _ (by change ¬ C.output < (14 : ℕ) + C.gates.length at hGe; omega)
    change (C.gates.foldl step (List.ofFn p0)).getD C.output false = true at hEv0
    rw [hDef] at hEv0
    exact Bool.noConfusion hEv0
  have hOutGe : (14 : ℕ) ≤ C.output := by
    by_contra hLt
    have hw14 : C.output < (14 : ℕ) := Nat.lt_of_not_ge hLt
    have h0 : (List.ofFn p0).getD C.output false = true := by
      have hP := hPref C.gates (List.ofFn p0) C.output (by rw [List.length_ofFn]; exact hw14)
      rw [← hP]; exact hEv0
    have h1 : (List.ofFn p1).getD C.output false = true := by
      have hP := hPref C.gates (List.ofFn p1) C.output (by rw [List.length_ofFn]; exact hw14)
      rw [← hP]; exact hEv1
    have hDisj : ∀ w : Fin (14 : ℕ), !((List.ofFn p0).getD w.val Bool.false && (List.ofFn p1).getD w.val Bool.false) = Bool.true := by decide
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
  have hOutIdxLt : C.output - (14 : ℕ) < C.gates.length := by
    change C.output < (14 : ℕ) + C.gates.length at hOutLt
    omega
  have h9Lt : ∀ g : ℕ, x9 g → g < C.gates.length := by
    intro g hg
    rcases hg with hEq | hIn
    · omega
    · exact lt_trans ((hConeInv C.gates).2 (C.output - (14 : ℕ)) hOutIdxLt g hIn) hOutIdxLt
  have hx11Lt : x11 < C.gates.length := h9Lt x11 h10_11.2.1
  have hx12Lt : x12 < C.gates.length := h9Lt x12 h10_12.2.1
  have hx20Lt : x20 < C.gates.length := h9Lt x20 h9_20
  have hx29Lt : x29 < C.gates.length := h9Lt x29 h9_29
  have hga29 : PEqualNP.MetaComplexity.NestedCover.gateAt C x29 = C.gates[x29]'hx29Lt := List.getD_eq_getElem _ _ hx29Lt
  have h29Or : PEqualNP.ReadTwo.isOr C x29 := by
    refine ⟨hx29Lt, ?_⟩
    rw [hga29]
    rcases hAO.1 (C.gates[x29]'hx29Lt) (List.getElem_mem hx29Lt) with hA | hO
    · exact False.elim (hNot7_29 (by change (PEqualNP.MetaComplexity.NestedCover.gateAt C x29).op = PEqualNP.CircuitLowerBounds.GateOp.and; rw [hga29]; exact hA))
    · exact hO
  have hgaOut : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (14 : ℕ)) = C.gates[C.output - (14 : ℕ)]'hOutIdxLt :=
    List.getD_eq_getElem _ _ hOutIdxLt
  rcases hAO.1 (C.gates[C.output - (14 : ℕ)]'hOutIdxLt) (List.getElem_mem hOutIdxLt) with hOutA | hOutO
  · have hOutAndP : PEqualNP.ReadTwo.isAnd C (C.output - (14 : ℕ)) := ⟨hOutIdxLt, by rw [hgaOut]; exact hOutA⟩
    have h29Strict : x8 x29 (C.output - (14 : ℕ)) := by
      rcases h9_29 with hEq | hIn
      · have hIdxEq : x29 = C.output - (14 : ℕ) := by omega
        have hOrAt : (PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (14 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.or := by
          rw [← hIdxEq]; exact h29Or.2
        have hAndAt : (PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (14 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and := hOutAndP.2
        exact False.elim (PEqualNP.CircuitLowerBounds.GateOp.noConfusion (hOrAt.symm.trans hAndAt))
      · exact hIn
    exact hOutAnd C hSz hAO ⟨hOutGe, hOutLt⟩ hOutAndP hNodup hFano x11 x12 x19 x20 x29 x21
      h11Ne12 hNot12 hNot21 ⟨⟨hx11Lt, h10_11.1⟩, h10_11.2⟩ ⟨⟨hx12Lt, h10_12.1⟩, h10_12.2⟩ h11_77
      h19Or hOpnd20 ⟨hx20Lt, h7_20⟩ h9_20 h19_77 hOther77 hOther07 h20_29 h29Strict h29Or h29_07
  · exact hOutOr C hSz hAO ⟨hOutGe, hOutLt⟩ ⟨hOutIdxLt, by rw [hgaOut]; exact hOutO⟩ hNodup hFano x11 x12 x19 x20 x29 x21
      h11Ne12 hNot12 hNot21 ⟨⟨hx11Lt, h10_11.1⟩, h10_11.2⟩ ⟨⟨hx12Lt, h10_12.1⟩, h10_12.2⟩ h11_77
      h19Or hOpnd20 ⟨hx20Lt, h7_20⟩ h9_20 h19_77 hOther77 hOther07 h20_29 h9_29 h29Or h29_07
