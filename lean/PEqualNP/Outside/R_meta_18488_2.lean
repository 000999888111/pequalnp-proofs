import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18488_2
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (42 : ℕ) ≤ x1.output ∧ x1.output + (1 : ℕ) = (42 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isAnd x1 (x1.output - (42 : ℕ)) →
        (∃ g, PEqualNP.ReadTwo.isOr x1 g) →
        (∀ (x4 : Fin (42 : ℕ) → Bool), x1.eval (List.ofFn x4) = Bool.true ↔ ∃ (x5 : Fin (42 : ℕ)) (x6 : Fin (42 : ℕ)), (↑x5 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x6 ∧ (↑x6 + (21 : ℕ) - ↑x5) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ x4 x5 = Bool.true ∧ x4 x6 = Bool.true) →
        ∃ (x5 : Finset (Finset (Fin (21 : ℕ)) × Finset (Fin (21 : ℕ)))),
          (∀ x6 ∈ x5, x6.1.Nonempty ∧ x6.2.Nonempty ∧ ∀ x8 ∈ x6.1, ∀ x10 ∈ x6.2, (↑x10 + (21 : ℕ) - ↑x8) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧
          (∀ (x6 x7 : Fin (21 : ℕ)), (↑x7 + (21 : ℕ) - ↑x6) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)] → ∃ x9 ∈ x5, x6 ∈ x9.1 ∧ x7 ∈ x9.2) ∧
          ∑ x6 ∈ x5, (x6.1.card + x6.2.card - (1 : ℕ)) ≤ List.countP (fun (x6 : PEqualNP.CircuitLowerBounds.Gate) => PEqualNP.CircuitLowerBounds.GateOp.casesOn x6.op Bool.false Bool.true Bool.false (fun (x7 : ℕ) => Bool.false) Bool.false) x1.gates + (1 : ℕ))
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (42 : ℕ) ≤ x1.output ∧ x1.output + (1 : ℕ) = (42 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isOr x1 (x1.output - (42 : ℕ)) →
        (∃ g, PEqualNP.ReadTwo.isAnd x1 g) →
        (∀ (x4 : Fin (42 : ℕ) → Bool), x1.eval (List.ofFn x4) = Bool.true ↔ ∃ (x5 : Fin (42 : ℕ)) (x6 : Fin (42 : ℕ)), (↑x5 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x6 ∧ (↑x6 + (21 : ℕ) - ↑x5) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ x4 x5 = Bool.true ∧ x4 x6 = Bool.true) →
        ∃ (x5 : Finset (Finset (Fin (21 : ℕ)) × Finset (Fin (21 : ℕ)))),
          (∀ x6 ∈ x5, x6.1.Nonempty ∧ x6.2.Nonempty ∧ ∀ x8 ∈ x6.1, ∀ x10 ∈ x6.2, (↑x10 + (21 : ℕ) - ↑x8) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧
          (∀ (x6 x7 : Fin (21 : ℕ)), (↑x7 + (21 : ℕ) - ↑x6) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)] → ∃ x9 ∈ x5, x6 ∈ x9.1 ∧ x7 ∈ x9.2) ∧
          ∑ x6 ∈ x5, (x6.1.card + x6.2.card - (1 : ℕ)) ≤ List.countP (fun (x6 : PEqualNP.CircuitLowerBounds.Gate) => PEqualNP.CircuitLowerBounds.GateOp.casesOn x6.op Bool.false Bool.true Bool.false (fun (x7 : ℕ) => Bool.false) Bool.false) x1.gates + (1 : ℕ)) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x1 → (∃ (x3 : Fin x1.gates.length), (x1.gates.get x3).op = PEqualNP.CircuitLowerBounds.GateOp.and) → (∀ (x4 : Fin (42 : ℕ) → Bool), x1.eval (List.ofFn x4) = Bool.true ↔ ∃ (x5 : Fin (42 : ℕ)) (x6 : Fin (42 : ℕ)), (↑x5 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x6 ∧ (↑x6 + (21 : ℕ) - ↑x5) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ x4 x5 = Bool.true ∧ x4 x6 = Bool.true) → ∃ (x5 : Finset (Finset (Fin (21 : ℕ)) × Finset (Fin (21 : ℕ)))), (∀ x6 ∈ x5, x6.1.Nonempty ∧ x6.2.Nonempty ∧ ∀ x8 ∈ x6.1, ∀ x10 ∈ x6.2, (↑x10 + (21 : ℕ) - ↑x8) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ (∀ (x6 x7 : Fin (21 : ℕ)), (↑x7 + (21 : ℕ) - ↑x6) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)] → ∃ x9 ∈ x5, x6 ∈ x9.1 ∧ x7 ∈ x9.2) ∧ ∑ x6 ∈ x5, (x6.1.card + x6.2.card - (1 : ℕ)) ≤ List.countP (fun (x6 : PEqualNP.CircuitLowerBounds.Gate) => PEqualNP.CircuitLowerBounds.GateOp.casesOn x6.op Bool.false Bool.true Bool.false (fun (x7 : ℕ) => Bool.false) Bool.false) x1.gates + (1 : ℕ) := by
  intro C hMono _ hSpec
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
  let p0 : Fin (42 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput (0 : Fin (42 : ℕ)) (21 : Fin (42 : ℕ))
  let p1 : Fin (42 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput (1 : Fin (42 : ℕ)) (22 : Fin (42 : ℕ))
  let s0 : List Bool := List.ofFn p0
  let s1 : List Bool := List.ofFn p1
  let sP : List Bool := List.ofFn (fun i : Fin (42 : ℕ) => decide (i = (0 : Fin (42 : ℕ))))
  let sL : List Bool := List.ofFn (fun i : Fin (42 : ℕ) => decide (i = (21 : Fin (42 : ℕ))))
  let sZ : List Bool := List.ofFn (fun (_ : Fin (42 : ℕ)) => false)
  have hs0L : s0.length = (42 : ℕ) := List.length_ofFn
  have hs1L : s1.length = (42 : ℕ) := List.length_ofFn
  have hsPL : sP.length = (42 : ℕ) := List.length_ofFn
  have hsLL : sL.length = (42 : ℕ) := List.length_ofFn
  have hsZL : sZ.length = (42 : ℕ) := List.length_ofFn
  have hDisj01 : ∀ w : Fin (42 : ℕ), !(s0.getD w.val Bool.false && s1.getD w.val Bool.false) = Bool.true := by decide
  have hOrBase : ∀ w : Fin (42 : ℕ), (!(s0.getD w.val Bool.false) || sP.getD w.val Bool.false || sL.getD w.val Bool.false) = Bool.true := by decide
  have hPos0 : C.eval s0 = Bool.true := (hSpec p0).mpr ⟨(0 : Fin (42 : ℕ)), (21 : Fin (42 : ℕ)), by decide, by decide, by decide⟩
  have hPos1 : C.eval s1 = Bool.true := (hSpec p1).mpr ⟨(1 : Fin (42 : ℕ)), (22 : Fin (42 : ℕ)), by decide, by decide, by decide⟩
  have hOutLt : C.output < (42 : ℕ) + C.size := by
    by_contra hGe
    have hGe' : (42 : ℕ) + C.gates.length ≤ C.output := by
      change ¬ C.output < (42 : ℕ) + C.gates.length at hGe
      omega
    have hL : (C.gates.foldl step s0).length = (42 : ℕ) + C.gates.length := by rw [hLen, hs0L]
    have hDef : C.eval s0 = Bool.false := by
      change (C.gates.foldl step s0).getD C.output false = false
      exact List.getD_eq_default _ _ (by omega)
    rw [hDef] at hPos0
    exact Bool.noConfusion hPos0
  have hOutGe : (42 : ℕ) ≤ C.output := by
    by_contra hLt
    have hw42 : C.output < (42 : ℕ) := Nat.lt_of_not_ge hLt
    have h0 : s0.getD C.output false = true := by
      have hP := hPref C.gates s0 C.output (by rw [hs0L]; exact hw42)
      rw [← hP]
      exact hPos0
    have h1 : s1.getD C.output false = true := by
      have hP := hPref C.gates s1 C.output (by rw [hs1L]; exact hw42)
      rw [← hP]
      exact hPos1
    have hd := hDisj01 ⟨C.output, hw42⟩
    rw [h0, h1] at hd
    exact Bool.noConfusion hd
  let k : ℕ := C.output - (42 : ℕ) + (1 : ℕ)
  have hkLe : k ≤ C.gates.length := by
    change C.output < (42 : ℕ) + C.gates.length at hOutLt
    dsimp only [k]
    omega
  let C' : PEqualNP.CircuitLowerBounds.Circuit := { gates := C.gates.take k, output := C.output }
  have hC'Len : C'.gates.length = k := by
    change (C.gates.take k).length = k
    rw [List.length_take]
    exact Nat.min_eq_left hkLe
  have hC'Out : (42 : ℕ) ≤ C'.output ∧ C'.output + (1 : ℕ) = (42 : ℕ) + C'.size := by
    change (42 : ℕ) ≤ C.output ∧ C.output + (1 : ℕ) = (42 : ℕ) + C'.gates.length
    rw [hC'Len]
    dsimp only [k]
    omega
  have hMono' : PEqualNP.MetaComplexity.Monotone2 C' := fun g hg => hMono g (List.mem_of_mem_take hg)
  have hEvalEq : ∀ (f : Fin (42 : ℕ) → Bool), C'.eval (List.ofFn f) = C.eval (List.ofFn f) := by
    intro f
    change (C'.gates.foldl step (List.ofFn f)).getD C.output false = (C.gates.foldl step (List.ofFn f)).getD C.output false
    have hSplit : C.gates = C'.gates ++ C.gates.drop k := (List.take_append_drop k C.gates).symm
    conv_rhs => rw [hSplit, List.foldl_append]
    have hPrefLen : (C'.gates.foldl step (List.ofFn f)).length = (42 : ℕ) + k := by
      rw [hLen, List.length_ofFn, hC'Len]
    exact (hPref (C.gates.drop k) (C'.gates.foldl step (List.ofFn f)) C.output (by rw [hPrefLen]; dsimp only [k]; omega)).symm
  have hSpec' : ∀ (x4 : Fin (42 : ℕ) → Bool), C'.eval (List.ofFn x4) = Bool.true ↔
      ∃ (x5 : Fin (42 : ℕ)) (x6 : Fin (42 : ℕ)),
        (↑x5 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x6 ∧ (↑x6 + (21 : ℕ) - ↑x5) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧
        x4 x5 = Bool.true ∧ x4 x6 = Bool.true := by
    intro f
    rw [hEvalEq f]
    exact hSpec f
  have hCountLe : List.countP (fun (x6 : PEqualNP.CircuitLowerBounds.Gate) => PEqualNP.CircuitLowerBounds.GateOp.casesOn x6.op Bool.false Bool.true Bool.false (fun (x7 : ℕ) => Bool.false) Bool.false) C'.gates ≤
      List.countP (fun (x6 : PEqualNP.CircuitLowerBounds.Gate) => PEqualNP.CircuitLowerBounds.GateOp.casesOn x6.op Bool.false Bool.true Bool.false (fun (x7 : ℕ) => Bool.false) Bool.false) C.gates := by
    have hSplit : C.gates = C'.gates ++ C.gates.drop k := (List.take_append_drop k C.gates).symm
    conv_rhs => rw [hSplit, List.countP_append]
    exact Nat.le_add_right _ _
  have hLiftCover :
      (∃ (x5 : Finset (Finset (Fin (21 : ℕ)) × Finset (Fin (21 : ℕ)))),
        (∀ x6 ∈ x5, x6.1.Nonempty ∧ x6.2.Nonempty ∧ ∀ x8 ∈ x6.1, ∀ x10 ∈ x6.2, (↑x10 + (21 : ℕ) - ↑x8) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧
        (∀ (x6 x7 : Fin (21 : ℕ)), (↑x7 + (21 : ℕ) - ↑x6) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)] → ∃ x9 ∈ x5, x6 ∈ x9.1 ∧ x7 ∈ x9.2) ∧
        ∑ x6 ∈ x5, (x6.1.card + x6.2.card - (1 : ℕ)) ≤ List.countP (fun (x6 : PEqualNP.CircuitLowerBounds.Gate) => PEqualNP.CircuitLowerBounds.GateOp.casesOn x6.op Bool.false Bool.true Bool.false (fun (x7 : ℕ) => Bool.false) Bool.false) C'.gates + (1 : ℕ)) →
      (∃ (x5 : Finset (Finset (Fin (21 : ℕ)) × Finset (Fin (21 : ℕ)))),
        (∀ x6 ∈ x5, x6.1.Nonempty ∧ x6.2.Nonempty ∧ ∀ x8 ∈ x6.1, ∀ x10 ∈ x6.2, (↑x10 + (21 : ℕ) - ↑x8) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧
        (∀ (x6 x7 : Fin (21 : ℕ)), (↑x7 + (21 : ℕ) - ↑x6) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)] → ∃ x9 ∈ x5, x6 ∈ x9.1 ∧ x7 ∈ x9.2) ∧
        ∑ x6 ∈ x5, (x6.1.card + x6.2.card - (1 : ℕ)) ≤ List.countP (fun (x6 : PEqualNP.CircuitLowerBounds.Gate) => PEqualNP.CircuitLowerBounds.GateOp.casesOn x6.op Bool.false Bool.true Bool.false (fun (x7 : ℕ) => Bool.false) Bool.false) C.gates + (1 : ℕ)) := by
    rintro ⟨x5, h1, h2, h3⟩
    exact ⟨x5, h1, h2, Nat.le_trans h3 (Nat.add_le_add_right hCountLe (1 : ℕ))⟩
  have hkOutLt : C'.output - (42 : ℕ) < C'.gates.length := by
    change C.output - (42 : ℕ) < C'.gates.length
    rw [hC'Len]
    dsimp only [k]
    omega
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C' (C'.output - (42 : ℕ)) = C'.gates[C'.output - (42 : ℕ)]'hkOutLt :=
    List.getD_eq_getElem _ _ hkOutLt
  have hPos0' : C'.eval s0 = Bool.true := by rw [hEvalEq p0]; exact hPos0
  have hPos1' : C'.eval s1 = Bool.true := by rw [hEvalEq p1]; exact hPos1
  rcases (hMono' (C'.gates[C'.output - (42 : ℕ)]'hkOutLt) (List.getElem_mem hkOutLt)).1 with hAnd | hOr
  · have hHasOr : ∃ g, PEqualNP.ReadTwo.isOr C' g := by
      by_contra hNoOr
      have hAllAnd : ∀ g ∈ C'.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and := by
        intro g hg
        rcases (hMono' g hg).1 with hA | hO
        · exact hA
        · rcases List.mem_iff_get.mp hg with ⟨idx, hidx⟩
          refine False.elim (hNoOr ⟨idx.val, idx.isLt, ?_⟩)
          have hgIdx : PEqualNP.MetaComplexity.NestedCover.gateAt C' idx.val = C'.gates[idx.val]'idx.isLt :=
            List.getD_eq_getElem _ _ idx.isLt
          rw [hgIdx]
          have hge : C'.gates[idx.val]'idx.isLt = g := hidx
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
          by_cases hw42 : w < (42 : ℕ)
          · have hd := hDisj01 ⟨w, hw42⟩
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
          have hl0 : (gs.foldl step s0).length = (42 : ℕ) + gs.length := by rw [hLen, hs0L]
          have hl1 : (gs.foldl step s1).length = (42 : ℕ) + gs.length := by rw [hLen, hs1L]
          have hlZ : (gs.foldl step sZ).length = (42 : ℕ) + gs.length := by rw [hLen, hsZL]
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h0 h1 ⊢
          by_cases hwLt : w < (42 : ℕ) + gs.length
          · change ((gs.foldl step s0) ++ [_]).getD w false = true at h0
            change ((gs.foldl step s1) ++ [_]).getD w false = true at h1
            change ((gs.foldl step sZ) ++ [_]).getD w false = true
            rw [List.getD_append _ _ _ _ (by omega)] at h0
            rw [List.getD_append _ _ _ _ (by omega)] at h1
            rw [List.getD_append _ _ _ _ (by omega)]
            exact ih hAllGs w h0 h1
          · by_cases hwEq : w = (42 : ℕ) + gs.length
            · subst hwEq
              change ((gs.foldl step s0) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step s0).getD i false)]).getD ((42 : ℕ) + gs.length) false = true at h0
              change ((gs.foldl step s1) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step s1).getD i false)]).getD ((42 : ℕ) + gs.length) false = true at h1
              change ((gs.foldl step sZ) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step sZ).getD i false)]).getD ((42 : ℕ) + gs.length) false = true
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
      have hZT : C'.eval sZ = Bool.true := hAndInv C'.gates hAllAnd C'.output hPos0' hPos1'
      rcases (hSpec' (fun _ => false)).mp hZT with ⟨_, _, _, hf, _⟩
      exact Bool.noConfusion hf
    exact hLiftCover (hOutAnd C' hMono' hC'Out ⟨hkOutLt, by rw [hga]; exact hAnd⟩ hHasOr hSpec')
  · have hHasAnd : ∃ g, PEqualNP.ReadTwo.isAnd C' g := by
      by_contra hNoAnd
      have hAllOr : ∀ g ∈ C'.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or := by
        intro g hg
        rcases (hMono' g hg).1 with hA | hO
        · rcases List.mem_iff_get.mp hg with ⟨idx, hidx⟩
          refine False.elim (hNoAnd ⟨idx.val, idx.isLt, ?_⟩)
          have hgIdx : PEqualNP.MetaComplexity.NestedCover.gateAt C' idx.val = C'.gates[idx.val]'idx.isLt :=
            List.getD_eq_getElem _ _ idx.isLt
          rw [hgIdx]
          have hge : C'.gates[idx.val]'idx.isLt = g := hidx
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
          by_cases hw42 : w < (42 : ℕ)
          · have hb := hOrBase ⟨w, hw42⟩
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
          have hl0 : (gs.foldl step s0).length = (42 : ℕ) + gs.length := by rw [hLen, hs0L]
          have hlP : (gs.foldl step sP).length = (42 : ℕ) + gs.length := by rw [hLen, hsPL]
          have hlL : (gs.foldl step sL).length = (42 : ℕ) + gs.length := by rw [hLen, hsLL]
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h0 ⊢
          by_cases hwLt : w < (42 : ℕ) + gs.length
          · change ((gs.foldl step s0) ++ [_]).getD w false = true at h0
            change ((gs.foldl step sP) ++ [_]).getD w false = true ∨ ((gs.foldl step sL) ++ [_]).getD w false = true
            rw [List.getD_append _ _ _ _ (by omega)] at h0
            rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
            exact ih hAllGs w h0
          · by_cases hwEq : w = (42 : ℕ) + gs.length
            · subst hwEq
              change ((gs.foldl step s0) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step s0).getD i false)]).getD ((42 : ℕ) + gs.length) false = true at h0
              change ((gs.foldl step sP) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step sP).getD i false)]).getD ((42 : ℕ) + gs.length) false = true ∨ ((gs.foldl step sL) ++ [g.op.eval (g.inputs.map fun i => (gs.foldl step sL).getD i false)]).getD ((42 : ℕ) + gs.length) false = true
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
      rcases hOrInv C'.gates hAllOr C'.output hPos0' with hPT | hLT
      · rcases (hSpec' (fun i : Fin (42 : ℕ) => decide (i = (0 : Fin (42 : ℕ))))).mp hPT with ⟨a, b, ⟨_, hbGe, _⟩, _, hbEq⟩
        have hb0 : b = (0 : Fin (42 : ℕ)) := of_decide_eq_true hbEq
        rw [hb0] at hbGe
        omega
      · rcases (hSpec' (fun i : Fin (42 : ℕ) => decide (i = (21 : Fin (42 : ℕ))))).mp hLT with ⟨a, b, ⟨haLt, _, _⟩, haEq, _⟩
        have ha21 : a = (21 : Fin (42 : ℕ)) := of_decide_eq_true haEq
        rw [ha21] at haLt
        omega
    exact hLiftCover (hOutOr C' hMono' hC'Out ⟨hkOutLt, by rw [hga]; exact hOr⟩ hHasAnd hSpec')
