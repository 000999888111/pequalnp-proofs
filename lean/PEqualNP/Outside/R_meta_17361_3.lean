import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17361_3
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (26 : ℕ) ≤ x1.output ∧ x1.output < (26 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isAnd x1 (x1.output - (26 : ℕ)) →
        (∃ g, PEqualNP.ReadTwo.isOr x1 g) →
        x1.size < (64 : ℕ) →
        ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.range (13 : ℕ)) x1 (1 : ℕ) →
        ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x1 (1 : ℕ) →
        (∀ (x6 x7 : Fin (13 : ℕ)), x6 ∈ PEqualNP.HeptadCover.singerLines3 x7 → x1.eval (PEqualNP.GenericRejection.incidenceInput {x6} {x7}) = Bool.true) →
        (∀ (x7 x8 : Finset (Fin (13 : ℕ))), x1.eval (PEqualNP.GenericRejection.incidenceInput x7 x8) = Bool.true → PEqualNP.GenericRejection.incidenceFun PEqualNP.HeptadCover.singerLines3 x7 x8 = Bool.true) →
        ∃ (x8 : Bool) (x9 : Fin (13 : ℕ)) (x10 : (x10 : Fin (5 : ℕ)) → Fin (x1.size - ↑x10)) (x11 : Fin (5 : ℕ) → ℕ),
          have x12 : PEqualNP.CircuitLowerBounds.Circuit := List.foldl (fun (x12 : PEqualNP.CircuitLowerBounds.Circuit) (x13 : Fin (5 : ℕ)) => PEqualNP.CircuitMoves.eraseGate (26 : ℕ) x12 (↑(x10 x13)) (x11 x13)) x1 (List.finRange (5 : ℕ));
          ∀ (x13 x14 : Finset (Fin (13 : ℕ))), (if x8 = Bool.true then x9 ∉ x13 else x9 ∉ x14) → x12.eval (PEqualNP.GenericRejection.incidenceInput x13 x14) = x1.eval (PEqualNP.GenericRejection.incidenceInput x13 x14))
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (26 : ℕ) ≤ x1.output ∧ x1.output < (26 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isOr x1 (x1.output - (26 : ℕ)) →
        (∃ g, PEqualNP.ReadTwo.isAnd x1 g) →
        x1.size < (64 : ℕ) →
        ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.range (13 : ℕ)) x1 (1 : ℕ) →
        ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x1 (1 : ℕ) →
        (∀ (x6 x7 : Fin (13 : ℕ)), x6 ∈ PEqualNP.HeptadCover.singerLines3 x7 → x1.eval (PEqualNP.GenericRejection.incidenceInput {x6} {x7}) = Bool.true) →
        (∀ (x7 x8 : Finset (Fin (13 : ℕ))), x1.eval (PEqualNP.GenericRejection.incidenceInput x7 x8) = Bool.true → PEqualNP.GenericRejection.incidenceFun PEqualNP.HeptadCover.singerLines3 x7 x8 = Bool.true) →
        ∃ (x8 : Bool) (x9 : Fin (13 : ℕ)) (x10 : (x10 : Fin (5 : ℕ)) → Fin (x1.size - ↑x10)) (x11 : Fin (5 : ℕ) → ℕ),
          have x12 : PEqualNP.CircuitLowerBounds.Circuit := List.foldl (fun (x12 : PEqualNP.CircuitLowerBounds.Circuit) (x13 : Fin (5 : ℕ)) => PEqualNP.CircuitMoves.eraseGate (26 : ℕ) x12 (↑(x10 x13)) (x11 x13)) x1 (List.finRange (5 : ℕ));
          ∀ (x13 x14 : Finset (Fin (13 : ℕ))), (if x8 = Bool.true then x9 ∉ x13 else x9 ∉ x14) → x12.eval (PEqualNP.GenericRejection.incidenceInput x13 x14) = x1.eval (PEqualNP.GenericRejection.incidenceInput x13 x14)) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.MetaComplexity.Monotone2 x1 →     x1.size < (64 : ℕ) →       ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.range (13 : ℕ)) x1 (1 : ℕ) →         ¬PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x1 (1 : ℕ) →           (∀ (x6 x7 : Fin (13 : ℕ)), x6 ∈ PEqualNP.HeptadCover.singerLines3 x7 → x1.eval (PEqualNP.GenericRejection.incidenceInput {x6} {x7}) = Bool.true) →             (∀ (x7 x8 : Finset (Fin (13 : ℕ))), x1.eval (PEqualNP.GenericRejection.incidenceInput x7 x8) = Bool.true → PEqualNP.GenericRejection.incidenceFun PEqualNP.HeptadCover.singerLines3 x7 x8 = Bool.true) →               ∃ (x8 : Bool) (x9 : Fin (13 : ℕ)) (x10 : (x10 : Fin (5 : ℕ)) → Fin (x1.size - ↑x10)) (x11 : Fin (5 : ℕ) → ℕ),                 have x12 : PEqualNP.CircuitLowerBounds.Circuit := List.foldl (fun (x12 : PEqualNP.CircuitLowerBounds.Circuit) (x13 : Fin (5 : ℕ)) => PEqualNP.CircuitMoves.eraseGate (26 : ℕ) x12 (↑(x10 x13)) (x11 x13)) x1 (List.finRange (5 : ℕ));                 ∀ (x13 x14 : Finset (Fin (13 : ℕ))), (if x8 = Bool.true then x9 ∉ x13 else x9 ∉ x14) → x12.eval (PEqualNP.GenericRejection.incidenceInput x13 x14) = x1.eval (PEqualNP.GenericRejection.incidenceInput x13 x14) := by
  intro C hMono hSz hD1 hD2 hPos hSound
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
  let s0 : List Bool := PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}
  let s1 : List Bool := PEqualNP.GenericRejection.incidenceInput {(1 : Fin (13 : ℕ))} {(1 : Fin (13 : ℕ))}
  let sP : List Bool := PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} (∅ : Finset (Fin (13 : ℕ)))
  let sL : List Bool := PEqualNP.GenericRejection.incidenceInput (∅ : Finset (Fin (13 : ℕ))) {(0 : Fin (13 : ℕ))}
  let sZ : List Bool := PEqualNP.GenericRejection.incidenceInput (∅ : Finset (Fin (13 : ℕ))) (∅ : Finset (Fin (13 : ℕ)))
  have hs0L : s0.length = (26 : ℕ) := by decide
  have hs1L : s1.length = (26 : ℕ) := by decide
  have hsPL : sP.length = (26 : ℕ) := by decide
  have hsLL : sL.length = (26 : ℕ) := by decide
  have hsZL : sZ.length = (26 : ℕ) := by decide
  have hDisj01 : ∀ w : Fin (26 : ℕ), !(s0.getD w.val Bool.false && s1.getD w.val Bool.false) = Bool.true := by decide
  have hOrBase : ∀ w : Fin (26 : ℕ), (!(s0.getD w.val Bool.false) || sP.getD w.val Bool.false || sL.getD w.val Bool.false) = Bool.true := by decide
  have hPos0 : C.eval s0 = Bool.true := hPos (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ)) (by decide)
  have hPos1 : C.eval s1 = Bool.true := hPos (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) (by decide)
  have hOutLt : C.output < (26 : ℕ) + C.size := by
    by_contra hGe
    have hGe' : (26 : ℕ) + C.gates.length ≤ C.output := by
      change ¬ C.output < (26 : ℕ) + C.gates.length at hGe
      omega
    have hL : (C.gates.foldl step s0).length = (26 : ℕ) + C.gates.length := by rw [hLen, hs0L]
    have hEv : C.eval s0 = Bool.false := by
      change (C.gates.foldl step s0).getD C.output false = false
      exact List.getD_eq_default _ _ (by omega)
    rw [hEv] at hPos0
    exact Bool.noConfusion hPos0
  have hOutGe : (26 : ℕ) ≤ C.output := by
    by_contra hLt
    have hw26 : C.output < (26 : ℕ) := Nat.lt_of_not_ge hLt
    have h0 : s0.getD C.output false = true := by
      have hP := hPref C.gates s0 C.output (by rw [hs0L]; exact hw26)
      rw [← hP]
      exact hPos0
    have h1 : s1.getD C.output false = true := by
      have hP := hPref C.gates s1 C.output (by rw [hs1L]; exact hw26)
      rw [← hP]
      exact hPos1
    have hd := hDisj01 ⟨C.output, hw26⟩
    rw [h0, h1] at hd
    exact Bool.noConfusion hd
  have hkLt : C.output - (26 : ℕ) < C.gates.length := by
    change C.output < (26 : ℕ) + C.gates.length at hOutLt
    omega
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (26 : ℕ)) = C.gates[C.output - (26 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  rcases (hMono (C.gates[C.output - (26 : ℕ)]'hkLt) (List.getElem_mem hkLt)).1 with hAnd | hOr
  · have hHasOr : ∃ g, PEqualNP.ReadTwo.isOr C g := by
      by_contra hNoOr
      have hAllAnd : ∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and := by
        intro g hg
        rcases (hMono g hg).1 with hA | hO
        · exact hA
        · rcases List.mem_iff_get.mp hg with ⟨idx, hidx⟩
          refine False.elim (hNoOr ⟨idx.val, idx.isLt, ?_⟩)
          have hgIdx : PEqualNP.MetaComplexity.NestedCover.gateAt C idx.val = C.gates[idx.val]'idx.isLt :=
            List.getD_eq_getElem _ _ idx.isLt
          rw [hgIdx]
          have hge : C.gates[idx.val]'idx.isLt = g := hidx
          rw [hge]
          exact hO
      have hAndInv : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate),
          (∀ g ∈ gs, g.op = PEqualNP.CircuitLowerBounds.GateOp.and) →
          ∀ (w : ℕ),
            (gs.foldl step s0).getD w false = true →
            (gs.foldl step s1).getD w false = true →
            (gs.foldl step sZ).getD w false = true := by
        intro gs
        induction gs using List.reverseRecOn with
        | nil =>
          intro _ w h0 h1
          simp only [List.foldl_nil] at h0 h1 ⊢
          by_cases hw26 : w < (26 : ℕ)
          · have hd := hDisj01 ⟨w, hw26⟩
            rw [h0, h1] at hd
            exact Bool.noConfusion hd
          · have hDef : s0.getD w false = false := List.getD_eq_default _ _ (by rw [hs0L]; omega)
            rw [hDef] at h0
            exact Bool.noConfusion h0
        | append_singleton gs g ih =>
          intro hAll w h0 h1
          have hAllGs : ∀ u ∈ gs, u.op = PEqualNP.CircuitLowerBounds.GateOp.and :=
            fun u hu => hAll u (List.mem_append_left [g] hu)
          have hgOp : g.op = PEqualNP.CircuitLowerBounds.GateOp.and :=
            hAll g (List.mem_append_right gs (List.mem_singleton_self g))
          have hl0 : (gs.foldl step s0).length = (26 : ℕ) + gs.length := by rw [hLen, hs0L]
          have hl1 : (gs.foldl step s1).length = (26 : ℕ) + gs.length := by rw [hLen, hs1L]
          have hlZ : (gs.foldl step sZ).length = (26 : ℕ) + gs.length := by rw [hLen, hsZL]
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h0 h1 ⊢
          by_cases hwLt : w < (26 : ℕ) + gs.length
          · change ((gs.foldl step s0) ++ [_]).getD w false = true at h0
            change ((gs.foldl step s1) ++ [_]).getD w false = true at h1
            change ((gs.foldl step sZ) ++ [_]).getD w false = true
            rw [List.getD_append _ _ _ _ (by omega)] at h0
            rw [List.getD_append _ _ _ _ (by omega)] at h1
            rw [List.getD_append _ _ _ _ (by omega)]
            exact ih hAllGs w h0 h1
          · by_cases hwEq : w = (26 : ℕ) + gs.length
            · subst hwEq
              change ((gs.foldl step s0) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step s0).getD i false)]).getD ((26 : ℕ) + gs.length) false = true at h0
              change ((gs.foldl step s1) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step s1).getD i false)]).getD ((26 : ℕ) + gs.length) false = true at h1
              change ((gs.foldl step sZ) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step sZ).getD i false)]).getD ((26 : ℕ) + gs.length) false = true
              rw [List.getD_append_right _ _ _ _ (by omega), hl0, Nat.sub_self] at h0
              rw [List.getD_append_right _ _ _ _ (by omega), hl1, Nat.sub_self] at h1
              rw [List.getD_append_right _ _ _ _ (by omega), hlZ, Nat.sub_self]
              rw [hgOp] at h0 h1 ⊢
              change (g.inputs.map fun i => (gs.foldl step s0).getD i false).all id = true at h0
              change (g.inputs.map fun i => (gs.foldl step s1).getD i false).all id = true at h1
              change (g.inputs.map fun i => (gs.foldl step sZ).getD i false).all id = true
              rw [List.all_eq_true] at h0 h1 ⊢
              intro b hb
              rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
              exact ih hAllGs i (h0 _ (List.mem_map.mpr ⟨i, hi, rfl⟩)) (h1 _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
            · have hDef : ((gs.foldl step s0) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step s0).getD i false)]).getD w false = false :=
                List.getD_eq_default _ _ (by rw [List.length_append, hl0, List.length_singleton]; omega)
              change ((gs.foldl step s0) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step s0).getD i false)]).getD w false = true at h0
              rw [hDef] at h0
              exact Bool.noConfusion h0
      have hZT : C.eval sZ = Bool.true := hAndInv C.gates hAllAnd C.output hPos0 hPos1
      have hIncZ : PEqualNP.GenericRejection.incidenceFun PEqualNP.HeptadCover.singerLines3 ∅ ∅ = Bool.true :=
        hSound ∅ ∅ hZT
      have hIncZF : PEqualNP.GenericRejection.incidenceFun PEqualNP.HeptadCover.singerLines3 ∅ ∅ = Bool.false := by decide
      rw [hIncZF] at hIncZ
      exact Bool.noConfusion hIncZ
    exact hOutAnd C hMono ⟨hOutGe, hOutLt⟩ ⟨hkLt, by rw [hga]; exact hAnd⟩ hHasOr hSz hD1 hD2 hPos hSound
  · have hHasAnd : ∃ g, PEqualNP.ReadTwo.isAnd C g := by
      by_contra hNoAnd
      have hAllOr : ∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or := by
        intro g hg
        rcases (hMono g hg).1 with hA | hO
        · rcases List.mem_iff_get.mp hg with ⟨idx, hidx⟩
          refine False.elim (hNoAnd ⟨idx.val, idx.isLt, ?_⟩)
          have hgIdx : PEqualNP.MetaComplexity.NestedCover.gateAt C idx.val = C.gates[idx.val]'idx.isLt :=
            List.getD_eq_getElem _ _ idx.isLt
          rw [hgIdx]
          have hge : C.gates[idx.val]'idx.isLt = g := hidx
          rw [hge]
          exact hA
        · exact hO
      have hOrInv : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate),
          (∀ g ∈ gs, g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
          ∀ (w : ℕ),
            (gs.foldl step s0).getD w false = true →
            (gs.foldl step sP).getD w false = true ∨ (gs.foldl step sL).getD w false = true := by
        intro gs
        induction gs using List.reverseRecOn with
        | nil =>
          intro _ w h0
          simp only [List.foldl_nil] at h0 ⊢
          by_cases hw26 : w < (26 : ℕ)
          · have hb := hOrBase ⟨w, hw26⟩
            rw [h0] at hb
            cases hP : sP.getD w false
            · rw [hP] at hb
              exact Or.inr hb
            · exact Or.inl rfl
          · have hDef : s0.getD w false = false := List.getD_eq_default _ _ (by rw [hs0L]; omega)
            rw [hDef] at h0
            exact Bool.noConfusion h0
        | append_singleton gs g ih =>
          intro hAll w h0
          have hAllGs : ∀ u ∈ gs, u.op = PEqualNP.CircuitLowerBounds.GateOp.or :=
            fun u hu => hAll u (List.mem_append_left [g] hu)
          have hgOp : g.op = PEqualNP.CircuitLowerBounds.GateOp.or :=
            hAll g (List.mem_append_right gs (List.mem_singleton_self g))
          have hl0 : (gs.foldl step s0).length = (26 : ℕ) + gs.length := by rw [hLen, hs0L]
          have hlP : (gs.foldl step sP).length = (26 : ℕ) + gs.length := by rw [hLen, hsPL]
          have hlL : (gs.foldl step sL).length = (26 : ℕ) + gs.length := by rw [hLen, hsLL]
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h0 ⊢
          by_cases hwLt : w < (26 : ℕ) + gs.length
          · change ((gs.foldl step s0) ++ [_]).getD w false = true at h0
            change ((gs.foldl step sP) ++ [_]).getD w false = true ∨ ((gs.foldl step sL) ++ [_]).getD w false = true
            rw [List.getD_append _ _ _ _ (by omega)] at h0
            rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
            exact ih hAllGs w h0
          · by_cases hwEq : w = (26 : ℕ) + gs.length
            · subst hwEq
              change ((gs.foldl step s0) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step s0).getD i false)]).getD ((26 : ℕ) + gs.length) false = true at h0
              change ((gs.foldl step sP) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step sP).getD i false)]).getD ((26 : ℕ) + gs.length) false = true ∨ ((gs.foldl step sL) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step sL).getD i false)]).getD ((26 : ℕ) + gs.length) false = true
              rw [List.getD_append_right _ _ _ _ (by omega), hl0, Nat.sub_self] at h0
              rw [List.getD_append_right _ _ _ _ (by omega), hlP, Nat.sub_self]
              rw [List.getD_append_right _ _ _ _ (by omega), hlL, Nat.sub_self]
              rw [hgOp] at h0 ⊢
              change (g.inputs.map fun i => (gs.foldl step s0).getD i false).any id = true at h0
              change (g.inputs.map fun i => (gs.foldl step sP).getD i false).any id = true ∨ (g.inputs.map fun i => (gs.foldl step sL).getD i false).any id = true
              rcases List.any_eq_true.mp h0 with ⟨b, hbMem, hbId⟩
              rcases List.mem_map.mp hbMem with ⟨i, hi, rfl⟩
              rcases ih hAllGs i hbId with hPi | hLi
              · exact Or.inl (List.any_eq_true.mpr ⟨true, List.mem_map.mpr ⟨i, hi, hPi⟩, rfl⟩)
              · exact Or.inr (List.any_eq_true.mpr ⟨true, List.mem_map.mpr ⟨i, hi, hLi⟩, rfl⟩)
            · have hDef : ((gs.foldl step s0) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step s0).getD i false)]).getD w false = false :=
                List.getD_eq_default _ _ (by rw [List.length_append, hl0, List.length_singleton]; omega)
              change ((gs.foldl step s0) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step s0).getD i false)]).getD w false = true at h0
              rw [hDef] at h0
              exact Bool.noConfusion h0
      rcases hOrInv C.gates hAllOr C.output hPos0 with hPT | hLT
      · have hIncP : PEqualNP.GenericRejection.incidenceFun PEqualNP.HeptadCover.singerLines3 {(0 : Fin (13 : ℕ))} ∅ = Bool.true :=
          hSound {(0 : Fin (13 : ℕ))} ∅ hPT
        have hIncPF : PEqualNP.GenericRejection.incidenceFun PEqualNP.HeptadCover.singerLines3 {(0 : Fin (13 : ℕ))} ∅ = Bool.false := by decide
        rw [hIncPF] at hIncP
        exact Bool.noConfusion hIncP
      · have hIncL : PEqualNP.GenericRejection.incidenceFun PEqualNP.HeptadCover.singerLines3 ∅ {(0 : Fin (13 : ℕ))} = Bool.true :=
          hSound ∅ {(0 : Fin (13 : ℕ))} hLT
        have hIncLF : PEqualNP.GenericRejection.incidenceFun PEqualNP.HeptadCover.singerLines3 ∅ {(0 : Fin (13 : ℕ))} = Bool.false := by decide
        rw [hIncLF] at hIncL
        exact Bool.noConfusion hIncL
    exact hOutOr C hMono ⟨hOutGe, hOutLt⟩ ⟨hkLt, by rw [hga]; exact hOr⟩ hHasAnd hSz hD1 hD2 hPos hSound
