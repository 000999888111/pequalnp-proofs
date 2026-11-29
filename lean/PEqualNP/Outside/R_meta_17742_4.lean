import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17742_4
    (hHasAndOut :
      have x1 : Fin (13 : ℕ) → Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3;
      have x2 : PEqualNP.CircuitLowerBounds.Circuit → Finset (Finset (Fin (13 : ℕ))) := fun (C : PEqualNP.CircuitLowerBounds.Circuit) => {Q ∈ PEqualNP.HeptadCover.quadrangles x1 | C.eval (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines x1 Q)) = Bool.true};
      have x3 : PEqualNP.CircuitLowerBounds.Circuit → PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (A B : PEqualNP.CircuitLowerBounds.Circuit) => A.gates = B.gates ∧ PEqualNP.MetaComplexity.Monotone2 A ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) A ∧ PEqualNP.GenericRejection.RightOnIncidentPairs x1 A ∧ PEqualNP.GenericRejection.RightOnIncidentPairs x1 B ∧ Disjoint (x2 A) (x2 B) ∧ (x2 A).Nonempty ∧ (x2 B).Nonempty;
      ∀ (x4 x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 x7 : Finset (Fin (13 : ℕ))),
        x3 x4 x5 →
        (26 : ℕ) ≤ x4.output ∧ x4.output < (26 : ℕ) + x4.size →
        (26 : ℕ) ≤ x5.output ∧ x5.output < (26 : ℕ) + x4.size →
        x4.output ≠ x5.output →
        PEqualNP.ReadTwo.isAnd x4 (x4.output - (26 : ℕ)) →
        x4.size < (63 : ℕ) →
        (∀ (A B : PEqualNP.CircuitLowerBounds.Circuit), x3 A B → x4.size ≤ A.size) →
        (∃ (g1 g2 : ℕ), PEqualNP.ReadTwo.isAnd x4 g1 ∧ PEqualNP.ReadTwo.isAnd x4 g2 ∧ PEqualNP.EdgeOwnership.InCone (26 : ℕ) x4 g1 g2) →
        x6 ∈ x2 x4 →
        x7 ∈ x2 x5 →
        ∃ (p l : Fin (13 : ℕ)), p ∈ x1 l ∧ (∀ Q ∈ [x6, x7], p ∉ Q ∧ l ∉ PEqualNP.HeptadCover.missLines x1 Q) ∧ ∃ (f : (i : Fin (7 : ℕ)) → Fin (x4.size - ↑i)) (r : Fin (7 : ℕ) → ℕ), ∀ C ∈ [x4, x5], ∀ (X Y : Finset (Fin (13 : ℕ))), p ∉ X → l ∉ Y → (List.foldl (fun (D : PEqualNP.CircuitLowerBounds.Circuit) (i : Fin (7 : ℕ)) => PEqualNP.CircuitMoves.eraseGate (26 : ℕ) D (↑(f i)) (r i)) C (List.finRange (7 : ℕ))).eval (PEqualNP.GenericRejection.incidenceInput X Y) = C.eval (PEqualNP.GenericRejection.incidenceInput X Y))
    (hBothOrOut :
      have x1 : Fin (13 : ℕ) → Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3;
      have x2 : PEqualNP.CircuitLowerBounds.Circuit → Finset (Finset (Fin (13 : ℕ))) := fun (C : PEqualNP.CircuitLowerBounds.Circuit) => {Q ∈ PEqualNP.HeptadCover.quadrangles x1 | C.eval (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines x1 Q)) = Bool.true};
      have x3 : PEqualNP.CircuitLowerBounds.Circuit → PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (A B : PEqualNP.CircuitLowerBounds.Circuit) => A.gates = B.gates ∧ PEqualNP.MetaComplexity.Monotone2 A ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) A ∧ PEqualNP.GenericRejection.RightOnIncidentPairs x1 A ∧ PEqualNP.GenericRejection.RightOnIncidentPairs x1 B ∧ Disjoint (x2 A) (x2 B) ∧ (x2 A).Nonempty ∧ (x2 B).Nonempty;
      ∀ (x4 x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 x7 : Finset (Fin (13 : ℕ))),
        x3 x4 x5 →
        (26 : ℕ) ≤ x4.output ∧ x4.output < x5.output ∧ x5.output < (26 : ℕ) + x4.size →
        PEqualNP.ReadTwo.isOr x4 (x4.output - (26 : ℕ)) →
        PEqualNP.ReadTwo.isOr x4 (x5.output - (26 : ℕ)) →
        x4.size < (63 : ℕ) →
        (∀ (A B : PEqualNP.CircuitLowerBounds.Circuit), x3 A B → x4.size ≤ A.size) →
        (∃ (g1 g2 : ℕ), PEqualNP.ReadTwo.isAnd x4 g1 ∧ PEqualNP.ReadTwo.isAnd x4 g2 ∧ PEqualNP.EdgeOwnership.InCone (26 : ℕ) x4 g1 g2) →
        x6 ∈ x2 x4 →
        x7 ∈ x2 x5 →
        ∃ (p l : Fin (13 : ℕ)), p ∈ x1 l ∧ (∀ Q ∈ [x6, x7], p ∉ Q ∧ l ∉ PEqualNP.HeptadCover.missLines x1 Q) ∧ ∃ (f : (i : Fin (7 : ℕ)) → Fin (x4.size - ↑i)) (r : Fin (7 : ℕ) → ℕ), ∀ C ∈ [x4, x5], ∀ (X Y : Finset (Fin (13 : ℕ))), p ∉ X → l ∉ Y → (List.foldl (fun (D : PEqualNP.CircuitLowerBounds.Circuit) (i : Fin (7 : ℕ)) => PEqualNP.CircuitMoves.eraseGate (26 : ℕ) D (↑(f i)) (r i)) C (List.finRange (7 : ℕ))).eval (PEqualNP.GenericRejection.incidenceInput X Y) = C.eval (PEqualNP.GenericRejection.incidenceInput X Y)) :
    have x1 : Fin (13 : ℕ) → Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3; have x2 : PEqualNP.CircuitLowerBounds.Circuit → Finset (Finset (Fin (13 : ℕ))) := fun (x2 : PEqualNP.CircuitLowerBounds.Circuit) => {x3 ∈ PEqualNP.HeptadCover.quadrangles x1 | x2.eval (PEqualNP.GenericRejection.incidenceInput x3 (PEqualNP.HeptadCover.missLines x1 x3)) = Bool.true}; have x3 : PEqualNP.CircuitLowerBounds.Circuit → PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x3 x4 : PEqualNP.CircuitLowerBounds.Circuit) => x3.gates = x4.gates ∧ PEqualNP.MetaComplexity.Monotone2 x3 ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x3 ∧ PEqualNP.GenericRejection.RightOnIncidentPairs x1 x3 ∧ PEqualNP.GenericRejection.RightOnIncidentPairs x1 x4 ∧ Disjoint (x2 x3) (x2 x4) ∧ (x2 x3).Nonempty ∧ (x2 x4).Nonempty; ∀ (x4 x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 x7 : Finset (Fin (13 : ℕ))), x3 x4 x5 → x4.size < (63 : ℕ) → (∀ (x10 x11 : PEqualNP.CircuitLowerBounds.Circuit), x3 x10 x11 → x4.size ≤ x10.size) → (∃ (x11 : ℕ) (x12 : ℕ), (PEqualNP.MetaComplexity.NestedCover.gateAt x4 x11).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x4 x12).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ PEqualNP.EdgeOwnership.InCone (26 : ℕ) x4 x11 x12) → x6 ∈ x2 x4 → x7 ∈ x2 x5 → ∃ (x14 : Fin (13 : ℕ)) (x15 : Fin (13 : ℕ)), x14 ∈ x1 x15 ∧ (∀ x16 ∈ [x6, x7], x14 ∉ x16 ∧ x15 ∉ PEqualNP.HeptadCover.missLines x1 x16) ∧ ∃ (x16 : (x16 : Fin (7 : ℕ)) → Fin (x4.size - ↑x16)) (x17 : Fin (7 : ℕ) → ℕ), ∀ x18 ∈ [x4, x5], ∀ (x20 x21 : Finset (Fin (13 : ℕ))), x14 ∉ x20 → x15 ∉ x21 → (List.foldl (fun (x24 : PEqualNP.CircuitLowerBounds.Circuit) (x25 : Fin (7 : ℕ)) => PEqualNP.CircuitMoves.eraseGate (26 : ℕ) x24 (↑(x16 x25)) (x17 x25)) x18 (List.finRange (7 : ℕ))).eval (PEqualNP.GenericRejection.incidenceInput x20 x21) = x18.eval (PEqualNP.GenericRejection.incidenceInput x20 x21) := by
  intro x1 x2 x3 x4 x5 x6 x7 h3 hSz hMin hNest hx6 hx7
  rcases h3 with ⟨hGates, hMono, hRB, hR4, hR5, hDisj, hNe4, hNe5⟩
  have h3Orig : x3 x4 x5 := ⟨hGates, hMono, hRB, hR4, hR5, hDisj, hNe4, hNe5⟩
  have hSzEq : x5.size = x4.size := congrArg List.length hGates.symm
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
  have hOutBounds : ∀ (C : PEqualNP.CircuitLowerBounds.Circuit),
      PEqualNP.GenericRejection.RightOnIncidentPairs x1 C →
      (26 : ℕ) ≤ C.output ∧ C.output < (26 : ℕ) + C.size := by
    intro C hR
    have h0 : C.eval (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}) = Bool.true :=
      hR (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ)) (by decide)
    have h1 : C.eval (PEqualNP.GenericRejection.incidenceInput {(1 : Fin (13 : ℕ))} {(1 : Fin (13 : ℕ))}) = Bool.true :=
      hR (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ)) (by decide)
    have hL0 : (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}).length = (26 : ℕ) := by decide
    have hL1 : (PEqualNP.GenericRejection.incidenceInput {(1 : Fin (13 : ℕ))} {(1 : Fin (13 : ℕ))}).length = (26 : ℕ) := by decide
    have hDisj01 : ∀ w : Fin (26 : ℕ), !((PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}).getD w.val Bool.false && (PEqualNP.GenericRejection.incidenceInput {(1 : Fin (13 : ℕ))} {(1 : Fin (13 : ℕ))}).getD w.val Bool.false) = Bool.true := by decide
    refine ⟨?_, ?_⟩
    · by_contra hLt
      have hw : C.output < (26 : ℕ) := Nat.lt_of_not_ge hLt
      have hb0 : (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}).getD C.output false = true := by
        have hP := hPref C.gates _ C.output (by rw [hL0]; exact hw)
        rw [← hP]; exact h0
      have hb1 : (PEqualNP.GenericRejection.incidenceInput {(1 : Fin (13 : ℕ))} {(1 : Fin (13 : ℕ))}).getD C.output false = true := by
        have hP := hPref C.gates _ C.output (by rw [hL1]; exact hw)
        rw [← hP]; exact h1
      have hd := hDisj01 ⟨C.output, hw⟩
      rw [hb0, hb1] at hd
      exact Bool.noConfusion hd
    · by_contra hGe
      have hWL : (C.gates.foldl step (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).length = (26 : ℕ) + C.gates.length := by
        rw [hLen, hL0]
      have hDef : (C.gates.foldl step (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD C.output false = false :=
        List.getD_eq_default _ _ (by change ¬ C.output < (26 : ℕ) + C.gates.length at hGe; omega)
      change (C.gates.foldl step (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD C.output false = true at h0
      rw [hDef] at h0
      exact Bool.noConfusion h0
  have hB4 : (26 : ℕ) ≤ x4.output ∧ x4.output < (26 : ℕ) + x4.size := hOutBounds x4 hR4
  have hB5 : (26 : ℕ) ≤ x5.output ∧ x5.output < (26 : ℕ) + x4.size := by
    have h := hOutBounds x5 hR5
    rw [hSzEq] at h
    exact h
  have hOutNe : x4.output ≠ x5.output := by
    intro hEq
    have hx6q := Finset.mem_filter.mp hx6
    have hEvEq : x5.eval (PEqualNP.GenericRejection.incidenceInput x6 (PEqualNP.HeptadCover.missLines x1 x6)) = x4.eval (PEqualNP.GenericRejection.incidenceInput x6 (PEqualNP.HeptadCover.missLines x1 x6)) := by
      change (x5.gates.foldl step _).getD x5.output false = (x4.gates.foldl step _).getD x4.output false
      rw [hGates, hEq]
    have hx6_5 : x6 ∈ x2 x5 := Finset.mem_filter.mpr ⟨hx6q.1, by rw [hEvEq]; exact hx6q.2⟩
    exact Finset.disjoint_left.mp hDisj hx6 hx6_5
  have hConeInv : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate),
      (gs.foldl (PEqualNP.EdgeOwnership.coneStep (26 : ℕ)) []).length = gs.length ∧
      ∀ (j : ℕ), j < gs.length → ∀ i ∈ (gs.foldl (PEqualNP.EdgeOwnership.coneStep (26 : ℕ)) []).getD j [], i < j := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => refine ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | append_singleton gs g ih =>
      rcases ih with ⟨ihLen, ihLt⟩
      have hStep : (gs ++ [g]).foldl (PEqualNP.EdgeOwnership.coneStep (26 : ℕ)) [] =
          PEqualNP.EdgeOwnership.coneStep (26 : ℕ) (gs.foldl (PEqualNP.EdgeOwnership.coneStep (26 : ℕ)) []) g := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hStep]
      change ((gs.foldl (PEqualNP.EdgeOwnership.coneStep (26 : ℕ)) []) ++ [_]).length = (gs ++ [g]).length ∧ _
      refine ⟨by rw [List.length_append, List.length_append, ihLen, List.length_singleton, List.length_singleton], ?_⟩
      intro j hj i hi
      rw [List.length_append, List.length_singleton] at hj
      change i ∈ ((gs.foldl (PEqualNP.EdgeOwnership.coneStep (26 : ℕ)) []) ++
        [(g.inputs.filter (fun w => decide ((26 : ℕ) ≤ w ∧ w < (26 : ℕ) + (gs.foldl (PEqualNP.EdgeOwnership.coneStep (26 : ℕ)) []).length))).flatMap
          (fun w => (w - (26 : ℕ)) :: (gs.foldl (PEqualNP.EdgeOwnership.coneStep (26 : ℕ)) []).getD (w - (26 : ℕ)) [])]).getD j [] at hi
      by_cases hjLt : j < gs.length
      · rw [List.getD_append _ _ _ _ (by omega)] at hi
        exact ihLt j hjLt i hi
      · have hjEq : j = gs.length := by omega
        subst hjEq
        rw [List.getD_append_right _ _ _ _ (by omega), ihLen, Nat.sub_self] at hi
        change i ∈ (g.inputs.filter (fun w => decide ((26 : ℕ) ≤ w ∧ w < (26 : ℕ) + gs.length))).flatMap
          (fun w => (w - (26 : ℕ)) :: (gs.foldl (PEqualNP.EdgeOwnership.coneStep (26 : ℕ)) []).getD (w - (26 : ℕ)) []) at hi
        rcases List.mem_flatMap.mp hi with ⟨w, hwFilt, hiMem⟩
        have hwB : (26 : ℕ) ≤ w ∧ w < (26 : ℕ) + gs.length :=
          of_decide_eq_true (List.mem_filter.mp hwFilt).2
        rcases List.mem_cons.mp hiMem with rfl | hiSub
        · omega
        · have := ihLt (w - (26 : ℕ)) (by omega) i hiSub
          omega
  have hNest' : ∃ (g1 g2 : ℕ), PEqualNP.ReadTwo.isAnd x4 g1 ∧ PEqualNP.ReadTwo.isAnd x4 g2 ∧ PEqualNP.EdgeOwnership.InCone (26 : ℕ) x4 g1 g2 := by
    rcases hNest with ⟨g1, g2, h1A, h2A, hIn⟩
    have hg2Lt : g2 < x4.gates.length := by
      by_contra hGe
      have hNil : (PEqualNP.EdgeOwnership.cones (26 : ℕ) x4).getD g2 [] = [] :=
        List.getD_eq_default _ _ (by change (x4.gates.foldl (PEqualNP.EdgeOwnership.coneStep (26 : ℕ)) []).length ≤ g2; rw [(hConeInv x4.gates).1]; omega)
      change g1 ∈ (PEqualNP.EdgeOwnership.cones (26 : ℕ) x4).getD g2 [] at hIn
      rw [hNil] at hIn
      exact False.elim (List.not_mem_nil hIn)
    have hg1Lt : g1 < x4.gates.length := lt_trans ((hConeInv x4.gates).2 g2 hg2Lt g1 hIn) hg2Lt
    exact ⟨g1, g2, ⟨hg1Lt, h1A⟩, ⟨hg2Lt, h2A⟩, hIn⟩
  have h3Swap : x3 x5 x4 := by
    refine ⟨hGates.symm, ?_, ?_, hR5, hR4, hDisj.symm, hNe5, hNe4⟩
    · intro g hg; exact hMono g (hGates ▸ hg)
    · intro j hj w hw
      have hj' : j < x4.gates.length := hGates.symm ▸ hj
      have hw' : w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x4 j).inputs := by
        change w ∈ (x5.gates.getD j _).inputs at hw
        rw [← hGates] at hw
        exact hw
      exact hRB j hj' w hw'
  have hNestSwap : ∃ (g1 g2 : ℕ), PEqualNP.ReadTwo.isAnd x5 g1 ∧ PEqualNP.ReadTwo.isAnd x5 g2 ∧ PEqualNP.EdgeOwnership.InCone (26 : ℕ) x5 g1 g2 := by
    rcases hNest' with ⟨g1, g2, ⟨h1Lt, h1A⟩, ⟨h2Lt, h2A⟩, hIn⟩
    refine ⟨g1, g2, ⟨hGates ▸ h1Lt, ?_⟩, ⟨hGates ▸ h2Lt, ?_⟩, ?_⟩
    · change (x5.gates.getD g1 _).op = PEqualNP.CircuitLowerBounds.GateOp.and; rw [← hGates]; exact h1A
    · change (x5.gates.getD g2 _).op = PEqualNP.CircuitLowerBounds.GateOp.and; rw [← hGates]; exact h2A
    · change g1 ∈ (x5.gates.foldl (PEqualNP.EdgeOwnership.coneStep (26 : ℕ)) []).getD g2 []; rw [← hGates]; exact hIn
  have hSwapConcl :
      (∃ (p l : Fin (13 : ℕ)), p ∈ x1 l ∧ (∀ Q ∈ [x7, x6], p ∉ Q ∧ l ∉ PEqualNP.HeptadCover.missLines x1 Q) ∧ ∃ (f : (i : Fin (7 : ℕ)) → Fin (x5.size - ↑i)) (r : Fin (7 : ℕ) → ℕ), ∀ C ∈ [x5, x4], ∀ (X Y : Finset (Fin (13 : ℕ))), p ∉ X → l ∉ Y → (List.foldl (fun (D : PEqualNP.CircuitLowerBounds.Circuit) (i : Fin (7 : ℕ)) => PEqualNP.CircuitMoves.eraseGate (26 : ℕ) D (↑(f i)) (r i)) C (List.finRange (7 : ℕ))).eval (PEqualNP.GenericRejection.incidenceInput X Y) = C.eval (PEqualNP.GenericRejection.incidenceInput X Y)) →
      (∃ (p l : Fin (13 : ℕ)), p ∈ x1 l ∧ (∀ Q ∈ [x6, x7], p ∉ Q ∧ l ∉ PEqualNP.HeptadCover.missLines x1 Q) ∧ ∃ (f : (i : Fin (7 : ℕ)) → Fin (x4.size - ↑i)) (r : Fin (7 : ℕ) → ℕ), ∀ C ∈ [x4, x5], ∀ (X Y : Finset (Fin (13 : ℕ))), p ∉ X → l ∉ Y → (List.foldl (fun (D : PEqualNP.CircuitLowerBounds.Circuit) (i : Fin (7 : ℕ)) => PEqualNP.CircuitMoves.eraseGate (26 : ℕ) D (↑(f i)) (r i)) C (List.finRange (7 : ℕ))).eval (PEqualNP.GenericRejection.incidenceInput X Y) = C.eval (PEqualNP.GenericRejection.incidenceInput X Y)) := by
    intro hEx
    rcases hEx with ⟨p, l, hpl, hAvoid, f, r, hErase⟩
    refine ⟨p, l, hpl, ?_, fun i => ⟨(f i).val, by rw [← hSzEq]; exact (f i).isLt⟩, r, ?_⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ2
      · exact hAvoid Q (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
      · rcases List.mem_cons.mp hQ2 with rfl | hNil
        · exact hAvoid Q (List.mem_cons.mpr (Or.inl rfl))
        · exact False.elim (List.not_mem_nil hNil)
    · intro C hC X Y hp hl
      rcases List.mem_cons.mp hC with rfl | hC2
      · exact hErase C (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))) X Y hp hl
      · rcases List.mem_cons.mp hC2 with rfl | hNil
        · exact hErase C (List.mem_cons.mpr (Or.inl rfl)) X Y hp hl
        · exact False.elim (List.not_mem_nil hNil)
  have hk4Lt : x4.output - (26 : ℕ) < x4.gates.length := by change (26 : ℕ) ≤ x4.output ∧ x4.output < (26 : ℕ) + x4.gates.length at hB4; omega
  have hk5Lt : x5.output - (26 : ℕ) < x4.gates.length := by change (26 : ℕ) ≤ x5.output ∧ x5.output < (26 : ℕ) + x4.gates.length at hB5; omega
  have hga4 : PEqualNP.MetaComplexity.NestedCover.gateAt x4 (x4.output - (26 : ℕ)) = x4.gates[x4.output - (26 : ℕ)]'hk4Lt := List.getD_eq_getElem _ _ hk4Lt
  have hga5 : PEqualNP.MetaComplexity.NestedCover.gateAt x4 (x5.output - (26 : ℕ)) = x4.gates[x5.output - (26 : ℕ)]'hk5Lt := List.getD_eq_getElem _ _ hk5Lt
  have h4Op : (x4.gates[x4.output - (26 : ℕ)]'hk4Lt).op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ (x4.gates[x4.output - (26 : ℕ)]'hk4Lt).op = PEqualNP.CircuitLowerBounds.GateOp.or :=
    (hMono (x4.gates[x4.output - (26 : ℕ)]'hk4Lt) (List.getElem_mem hk4Lt)).1
  have h5Op : (x4.gates[x5.output - (26 : ℕ)]'hk5Lt).op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ (x4.gates[x5.output - (26 : ℕ)]'hk5Lt).op = PEqualNP.CircuitLowerBounds.GateOp.or :=
    (hMono (x4.gates[x5.output - (26 : ℕ)]'hk5Lt) (List.getElem_mem hk5Lt)).1
  rcases h4Op with h4A | h4O
  · exact hHasAndOut x4 x5 x6 x7 h3Orig hB4 hB5 hOutNe ⟨hk4Lt, by rw [hga4]; exact h4A⟩ hSz hMin hNest' hx6 hx7
  · rcases h5Op with h5A | h5O
    · have h5And5 : PEqualNP.ReadTwo.isAnd x5 (x5.output - (26 : ℕ)) := by
        refine ⟨hGates ▸ hk5Lt, ?_⟩
        change (x5.gates.getD (x5.output - (26 : ℕ)) _).op = PEqualNP.CircuitLowerBounds.GateOp.and
        rw [← hGates]
        change (PEqualNP.MetaComplexity.NestedCover.gateAt x4 (x5.output - (26 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and
        rw [hga5]; exact h5A
      exact hSwapConcl (hHasAndOut x5 x4 x7 x6 h3Swap (by rw [hSzEq]; exact hB5) (by rw [hSzEq]; exact hB4) hOutNe.symm h5And5 (by rw [hSzEq]; exact hSz) (fun A B hAB => by rw [hSzEq]; exact hMin A B hAB) hNestSwap hx7 hx6)
    · by_cases hOrd : x4.output < x5.output
      · exact hBothOrOut x4 x5 x6 x7 h3Orig ⟨hB4.1, hOrd, hB5.2⟩ ⟨hk4Lt, by rw [hga4]; exact h4O⟩ ⟨hk5Lt, by rw [hga5]; exact h5O⟩ hSz hMin hNest' hx6 hx7
      · have h5Or5 : PEqualNP.ReadTwo.isOr x5 (x5.output - (26 : ℕ)) := by
          refine ⟨hGates ▸ hk5Lt, ?_⟩
          change (x5.gates.getD (x5.output - (26 : ℕ)) _).op = PEqualNP.CircuitLowerBounds.GateOp.or
          rw [← hGates]
          change (PEqualNP.MetaComplexity.NestedCover.gateAt x4 (x5.output - (26 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.or
          rw [hga5]; exact h5O
        have h4Or5 : PEqualNP.ReadTwo.isOr x5 (x4.output - (26 : ℕ)) := by
          refine ⟨hGates ▸ hk4Lt, ?_⟩
          change (x5.gates.getD (x4.output - (26 : ℕ)) _).op = PEqualNP.CircuitLowerBounds.GateOp.or
          rw [← hGates]
          change (PEqualNP.MetaComplexity.NestedCover.gateAt x4 (x4.output - (26 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.or
          rw [hga4]; exact h4O
        exact hSwapConcl (hBothOrOut x5 x4 x7 x6 h3Swap ⟨hB5.1, by omega, by rw [hSzEq]; exact hB4.2⟩ h5Or5 h4Or5 (by rw [hSzEq]; exact hSz) (fun A B hAB => by rw [hSzEq]; exact hMin A B hAB) hNestSwap hx7 hx6)
