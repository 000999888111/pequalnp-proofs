import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8357_4
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.size ≤ (27 : ℕ) →
        x1.output + (1 : ℕ) = (14 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isAnd x1 (x1.size - (1 : ℕ)) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (∀ x5 ∈ x1.gates, x5.inputs.Nodup) →
        (∀ (x6 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x6) = Bool.true ↔ ∃ (x7 : Fin (7 : ℕ)) (x8 : Fin (7 : ℕ)), (x7 = x8 ∨ x7 = x8 + (1 : Fin (7 : ℕ)) ∨ x7 = x8 + (3 : Fin (7 : ℕ))) ∧ x6 (Fin.castAdd (7 : ℕ) x7) = Bool.true ∧ x6 (Fin.natAdd (7 : ℕ) x8) = Bool.true) →
        have pi : Fin (14 : ℕ) → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput;
        have x7 : ℕ → Bool := PEqualNP.ReadTwo.wval x1 (pi (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)));
        have x8 : ℕ → Bool := PEqualNP.ReadTwo.wval x1 (pi (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)));
        have x9 : ℕ → Bool := PEqualNP.ReadTwo.wval x1 (pi (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)));
        have x10 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;
        have x11 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;
        have x12 : ℕ → Prop := fun (x12 : ℕ) => PEqualNP.ReadTwo.isAnd x1 x12 ∧ x7 ((14 : ℕ) + x12) = Bool.true ∧ x8 ((14 : ℕ) + x12) = Bool.false ∧ x9 ((14 : ℕ) + x12) = Bool.false;
        have x13 : ℕ → Prop := fun (x13 : ℕ) => x12 x13 ∧ ∀ (x14 : Fin (2 : ℕ)), x8 (x10 x13 x14) = Bool.true ∨ x9 (x10 x13 x14) = Bool.true;
        ∀ (x14 x15 x25 : ℕ) (x26 x27 : Fin (2 : ℕ)),
          x25 < x14 →
          x14 < x15 →
          x15 < x1.size - (1 : ℕ) →
          ¬x11 x14 x15 →
          ¬x11 x15 x14 →
          x11 x14 (x1.size - (1 : ℕ)) →
          x11 x15 (x1.size - (1 : ℕ)) →
          x12 x14 →
          x12 x15 →
          x13 x25 →
          x11 x25 x14 →
          x11 x25 x15 →
          (∀ (x23 : Fin (2 : ℕ)), x8 (x10 x14 x23) = Bool.false) →
          (∀ (x24 : Fin (2 : ℕ)), x9 (x10 x15 x24) = Bool.false) →
          x9 (x10 x14 x26) = Bool.true →
          x8 (x10 x15 x27) = Bool.true →
          False)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.size ≤ (27 : ℕ) →
        x1.output + (1 : ℕ) = (14 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isOr x1 (x1.size - (1 : ℕ)) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (∀ x5 ∈ x1.gates, x5.inputs.Nodup) →
        (∀ (x6 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x6) = Bool.true ↔ ∃ (x7 : Fin (7 : ℕ)) (x8 : Fin (7 : ℕ)), (x7 = x8 ∨ x7 = x8 + (1 : Fin (7 : ℕ)) ∨ x7 = x8 + (3 : Fin (7 : ℕ))) ∧ x6 (Fin.castAdd (7 : ℕ) x7) = Bool.true ∧ x6 (Fin.natAdd (7 : ℕ) x8) = Bool.true) →
        have pi : Fin (14 : ℕ) → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput;
        have x7 : ℕ → Bool := PEqualNP.ReadTwo.wval x1 (pi (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)));
        have x8 : ℕ → Bool := PEqualNP.ReadTwo.wval x1 (pi (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)));
        have x9 : ℕ → Bool := PEqualNP.ReadTwo.wval x1 (pi (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)));
        have x10 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;
        have x11 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;
        have x12 : ℕ → Prop := fun (x12 : ℕ) => PEqualNP.ReadTwo.isAnd x1 x12 ∧ x7 ((14 : ℕ) + x12) = Bool.true ∧ x8 ((14 : ℕ) + x12) = Bool.false ∧ x9 ((14 : ℕ) + x12) = Bool.false;
        have x13 : ℕ → Prop := fun (x13 : ℕ) => x12 x13 ∧ ∀ (x14 : Fin (2 : ℕ)), x8 (x10 x13 x14) = Bool.true ∨ x9 (x10 x13 x14) = Bool.true;
        ∀ (x14 x15 x25 : ℕ) (x26 x27 : Fin (2 : ℕ)),
          x25 < x14 →
          x14 < x15 →
          x15 < x1.size - (1 : ℕ) →
          ¬x11 x14 x15 →
          ¬x11 x15 x14 →
          x11 x14 (x1.size - (1 : ℕ)) →
          x11 x15 (x1.size - (1 : ℕ)) →
          x12 x14 →
          x12 x15 →
          x13 x25 →
          x11 x25 x14 →
          x11 x25 x15 →
          (∀ (x23 : Fin (2 : ℕ)), x8 (x10 x14 x23) = Bool.false) →
          (∀ (x24 : Fin (2 : ℕ)), x9 (x10 x15 x24) = Bool.false) →
          x9 (x10 x14 x26) = Bool.true →
          x8 (x10 x15 x27) = Bool.true →
          False) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   x1.size ≤ (27 : ℕ) →     x1.output + (1 : ℕ) = (14 : ℕ) + x1.size →       PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →         (∀ x5 ∈ x1.gates, x5.inputs.Nodup) →           (∀ (x6 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x6) = Bool.true ↔ ∃ (x7 : Fin (7 : ℕ)) (x8 : Fin (7 : ℕ)), (x7 = x8 ∨ x7 = x8 + (1 : Fin (7 : ℕ)) ∨ x7 = x8 + (3 : Fin (7 : ℕ))) ∧ x6 (Fin.castAdd (7 : ℕ) x7) = Bool.true ∧ x6 (Fin.natAdd (7 : ℕ) x8) = Bool.true) →             have x7 : ℕ → Bool := fun (x7 : ℕ) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 x7 (PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)));             have x8 : ℕ → Bool := fun (x8 : ℕ) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 x8 (PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)));             have x9 : ℕ → Bool := fun (x9 : ℕ) => PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 x9 (PEqualNP.EdgeOwnership.pairInput (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)));             have x10 : ℕ → Fin (2 : ℕ) → ℕ := PEqualNP.TopForm.opnd x1;             have x11 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;             have x12 : ℕ → Prop := fun (x12 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x12).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ x7 ((14 : ℕ) + x12) = Bool.true ∧ x8 ((14 : ℕ) + x12) = Bool.false ∧ x9 ((14 : ℕ) + x12) = Bool.false;             have x13 : ℕ → Prop := fun (x13 : ℕ) => x12 x13 ∧ ∀ (x14 : Fin (2 : ℕ)), x8 (x10 x13 x14) = Bool.true ∨ x9 (x10 x13 x14) = Bool.true;             ∀ (x14 x15 : ℕ), x14 < x15 → ¬x11 x14 x15 → ¬x11 x15 x14 → x11 x14 (x1.size - (1 : ℕ)) → x11 x15 (x1.size - (1 : ℕ)) → x12 x14 → x12 x15 → (∀ (x23 : Fin (2 : ℕ)), x8 (x10 x14 x23) = Bool.false) → (∀ (x24 : Fin (2 : ℕ)), x9 (x10 x15 x24) = Bool.false) → (∃ (x25 : ℕ), x13 x25 ∧ x11 x25 x14 ∧ x11 x25 x15 ∧ (∃ (x26 : Fin (2 : ℕ)), x9 (x10 x14 x26) = Bool.true) ∧ ∃ (x26 : Fin (2 : ℕ)), x8 (x10 x15 x26) = Bool.true) → False := by
  intro C hSz hOut hAO hNd hEv x7 x8 x9 x10 x11 x12 x13 x14 x15 hLt hN1 hN2 hR1 hR2 hA14 hA15 hZ14 hZ15 hEx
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
  have hToIsAnd : ∀ j : ℕ, (PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = PEqualNP.CircuitLowerBounds.GateOp.and → PEqualNP.ReadTwo.isAnd C j := by
    intro j hj
    refine ⟨?_, hj⟩
    by_contra hge
    have hge : C.gates.length ≤ j := Nat.le_of_not_lt hge
    have hdef : PEqualNP.MetaComplexity.NestedCover.gateAt C j = { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [] } :=
      List.getD_eq_default C.gates _ hge
    rw [hdef] at hj
    exact PEqualNP.CircuitLowerBounds.GateOp.noConfusion hj
  rcases hEx with ⟨x25, h13_25, h25_14, h25_15, ⟨x26, hx26⟩, ⟨x27, hx27⟩⟩
  have h25Lt : x25 < x14 :=
    hConeInv C.gates [] (fun _ _ h => False.elim (List.not_mem_nil h)) x14 x25 h25_14
  have h15Lt : x15 < C.size - (1 : ℕ) :=
    hConeInv C.gates [] (fun _ _ h => False.elim (List.not_mem_nil h)) (C.size - (1 : ℕ)) x15 hR2
  have hLastLt : C.size - (1 : ℕ) < C.gates.length := by
    change C.gates.length - (1 : ℕ) < C.gates.length
    change x15 < C.gates.length - (1 : ℕ) at h15Lt
    omega
  have hgaLast : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.size - (1 : ℕ)) = C.gates[C.size - (1 : ℕ)]'hLastLt :=
    List.getD_eq_getElem _ _ hLastLt
  have hA14' : PEqualNP.ReadTwo.isAnd C x14 ∧ x7 ((14 : ℕ) + x14) = Bool.true ∧ x8 ((14 : ℕ) + x14) = Bool.false ∧ x9 ((14 : ℕ) + x14) = Bool.false :=
    ⟨hToIsAnd x14 hA14.1, hA14.2⟩
  have hA15' : PEqualNP.ReadTwo.isAnd C x15 ∧ x7 ((14 : ℕ) + x15) = Bool.true ∧ x8 ((14 : ℕ) + x15) = Bool.false ∧ x9 ((14 : ℕ) + x15) = Bool.false :=
    ⟨hToIsAnd x15 hA15.1, hA15.2⟩
  have h13_25' : (PEqualNP.ReadTwo.isAnd C x25 ∧ x7 ((14 : ℕ) + x25) = Bool.true ∧ x8 ((14 : ℕ) + x25) = Bool.false ∧ x9 ((14 : ℕ) + x25) = Bool.false) ∧ ∀ (x14 : Fin (2 : ℕ)), x8 (x10 x25 x14) = Bool.true ∨ x9 (x10 x25 x14) = Bool.true :=
    ⟨⟨hToIsAnd x25 h13_25.1.1, h13_25.1.2⟩, h13_25.2⟩
  rcases hAO.1 (C.gates[C.size - (1 : ℕ)]'hLastLt) (List.getElem_mem hLastLt) with hAnd | hOr
  · exact hOutAnd C hSz hOut ⟨hLastLt, by rw [hgaLast]; exact hAnd⟩ hAO hNd hEv x14 x15 x25 x26 x27 h25Lt hLt h15Lt hN1 hN2 hR1 hR2 hA14' hA15' h13_25' h25_14 h25_15 hZ14 hZ15 hx26 hx27
  · exact hOutOr C hSz hOut ⟨hLastLt, by rw [hgaLast]; exact hOr⟩ hAO hNd hEv x14 x15 x25 x26 x27 h25Lt hLt h15Lt hN1 hN2 hR1 hR2 hA14' hA15' h13_25' h25_14 h25_15 hZ14 hZ15 hx26 hx27
