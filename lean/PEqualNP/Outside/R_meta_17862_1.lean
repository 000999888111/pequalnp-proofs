import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17862_1
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : List ℕ),
        x2.length ≤ (2 : ℕ) →
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (27 : ℕ) ≤ x1.output ∧ x1.output < (27 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isAnd x1 (x1.output - (27 : ℕ)) →
        (∀ (x5 : Fin x1.gates.length), ∀ x6 ∈ (x1.gates.get x5).inputs, x6 < (27 : ℕ) + ↑x5) →
        have x6 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
        have x7 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x7 x8 : Fin (13 : ℕ)) => (List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 = x7)) ++ List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 = x8);
        have x8 : Finset (Fin (13 : ℕ)) → List Bool := fun (x8 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 ∈ x8)) ++ List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (∀ x10 ∈ x8, x10 - x9 ∉ x6);
        have x9 : Finset (Fin (13 : ℕ)) → Prop := fun (x9 : Finset (Fin (13 : ℕ))) => x9.card = (4 : ℕ) ∧ ∀ (x10 : Fin (13 : ℕ)), {x11 ∈ x9 | x11 - x10 ∈ x6}.card ≤ (2 : ℕ);
        have x10 : List Bool → List Bool := fun (x10 : List Bool) => x10 ++ [x2.any fun (x11 : ℕ) => x10.getD x11 Bool.false];
        (∀ (x11 x12 : Fin (13 : ℕ)), x11 - x12 ∈ x6 → x1.eval (x10 (x7 x11 x12)) = Bool.true) →
        (∀ (x12 : Finset (Fin (13 : ℕ))), x9 x12 → x1.eval (x10 (x8 x12)) = Bool.false) →
        (¬∃ (x13 : Fin x1.gates.length), ∃ x14 ∈ (x1.gates.get x13).inputs, (x1.gates.get x13).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (27 : ℕ) ≤ x14 ∧ ∃ (x15 : Fin x1.gates.length), x14 = (27 : ℕ) + ↑x15 ∧ (x1.gates.get x15).op = PEqualNP.CircuitLowerBounds.GateOp.and) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (63 : ℕ) ≤ x1.size)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : List ℕ),
        x2.length ≤ (2 : ℕ) →
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (27 : ℕ) ≤ x1.output ∧ x1.output < (27 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isOr x1 (x1.output - (27 : ℕ)) →
        (∀ (x5 : Fin x1.gates.length), ∀ x6 ∈ (x1.gates.get x5).inputs, x6 < (27 : ℕ) + ↑x5) →
        have x6 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
        have x7 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x7 x8 : Fin (13 : ℕ)) => (List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 = x7)) ++ List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 = x8);
        have x8 : Finset (Fin (13 : ℕ)) → List Bool := fun (x8 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 ∈ x8)) ++ List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (∀ x10 ∈ x8, x10 - x9 ∉ x6);
        have x9 : Finset (Fin (13 : ℕ)) → Prop := fun (x9 : Finset (Fin (13 : ℕ))) => x9.card = (4 : ℕ) ∧ ∀ (x10 : Fin (13 : ℕ)), {x11 ∈ x9 | x11 - x10 ∈ x6}.card ≤ (2 : ℕ);
        have x10 : List Bool → List Bool := fun (x10 : List Bool) => x10 ++ [x2.any fun (x11 : ℕ) => x10.getD x11 Bool.false];
        (∀ (x11 x12 : Fin (13 : ℕ)), x11 - x12 ∈ x6 → x1.eval (x10 (x7 x11 x12)) = Bool.true) →
        (∀ (x12 : Finset (Fin (13 : ℕ))), x9 x12 → x1.eval (x10 (x8 x12)) = Bool.false) →
        (¬∃ (x13 : Fin x1.gates.length), ∃ x14 ∈ (x1.gates.get x13).inputs, (x1.gates.get x13).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (27 : ℕ) ≤ x14 ∧ ∃ (x15 : Fin x1.gates.length), x14 = (27 : ℕ) + ↑x15 ∧ (x1.gates.get x15).op = PEqualNP.CircuitLowerBounds.GateOp.and) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (63 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : List ℕ),   x2.length ≤ (2 : ℕ) →     PEqualNP.MetaComplexity.Monotone2 x1 →       (∀ (x5 : Fin x1.gates.length), ∀ x6 ∈ (x1.gates.get x5).inputs, x6 < (27 : ℕ) + ↑x5) →         have x6 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};         have x7 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x7 x8 : Fin (13 : ℕ)) => (List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 = x7)) ++ List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 = x8);         have x8 : Finset (Fin (13 : ℕ)) → List Bool := fun (x8 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 ∈ x8)) ++ List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (∀ x10 ∈ x8, x10 - x9 ∉ x6);         have x9 : Finset (Fin (13 : ℕ)) → Prop := fun (x9 : Finset (Fin (13 : ℕ))) => x9.card = (4 : ℕ) ∧ ∀ (x10 : Fin (13 : ℕ)), {x11 ∈ x9 | x11 - x10 ∈ x6}.card ≤ (2 : ℕ);         have x10 : List Bool → List Bool := fun (x10 : List Bool) => x10 ++ [x2.any fun (x11 : ℕ) => x10.getD x11 Bool.false];         (∀ (x11 x12 : Fin (13 : ℕ)), x11 - x12 ∈ x6 → x1.eval (x10 (x7 x11 x12)) = Bool.true) → (∀ (x12 : Finset (Fin (13 : ℕ))), x9 x12 → x1.eval (x10 (x8 x12)) = Bool.false) → (¬∃ (x13 : Fin x1.gates.length), ∃ x14 ∈ (x1.gates.get x13).inputs, (x1.gates.get x13).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (27 : ℕ) ≤ x14 ∧ ∃ (x15 : Fin x1.gates.length), x14 = (27 : ℕ) + ↑x15 ∧ (x1.gates.get x15).op = PEqualNP.CircuitLowerBounds.GateOp.and) → (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and → (63 : ℕ) ≤ x1.size := by
  intro C x2 hx2Len hMono hRB x6 x7 x8 x9 x10 hInc hQuad hNoAA hLastAnd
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
  have hx7Len : ∀ (p l : Fin (13 : ℕ)), (x7 p l).length = (26 : ℕ) := by
    intro p l
    dsimp only [x7]
    rw [List.length_append, List.length_ofFn, List.length_ofFn]
  have hx10Len : ∀ (p l : Fin (13 : ℕ)), (x10 (x7 p l)).length = (27 : ℕ) := by
    intro p l
    dsimp only [x10]
    rw [List.length_append, List.length_singleton, hx7Len p l]
  have hDiagTrue : ∀ (p : Fin (13 : ℕ)), C.eval (x10 (x7 p p)) = true := by
    intro p
    refine hInc p p ?_
    rw [sub_self]
    exact Finset.mem_insert_self (0 : Fin (13 : ℕ)) _
  have hOutLt : C.output < (27 : ℕ) + C.size := by
    by_contra hge
    have hge : (27 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (x10 (x7 (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ))))).getD C.output false = true :=
      hDiagTrue (0 : Fin (13 : ℕ))
    have hl : (C.gates.foldl step (x10 (x7 (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ))))).length = (27 : ℕ) + C.size := by
      rw [hLen, hx10Len]
      rfl
    have hdf : (C.gates.foldl step (x10 (x7 (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ))))).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hPairHit : ∀ (p : Fin (13 : ℕ)) (i : ℕ), (x7 p p).getD i false = true → i = p.val ∨ i = (13 : ℕ) + p.val := by
    intro p i hi
    by_cases hlt13 : i < (13 : ℕ)
    · dsimp only [x7] at hi
      rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact hlt13)] at hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hi
      simp only [hlt13, ↓reduceDIte, Option.getD_some] at hi
      have hEq : (⟨i, hlt13⟩ : Fin (13 : ℕ)) = p := of_decide_eq_true hi
      exact Or.inl (congrArg Fin.val hEq)
    · by_cases hlt26 : i < (26 : ℕ)
      · dsimp only [x7] at hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_ofFn]; omega)] at hi
        rw [List.length_ofFn, List.getElem?_ofFn] at hi
        have hsub : i - (13 : ℕ) < (13 : ℕ) := by omega
        simp only [hsub, ↓reduceDIte, Option.getD_some] at hi
        have hEq : (⟨i - (13 : ℕ), hsub⟩ : Fin (13 : ℕ)) = p := of_decide_eq_true hi
        have hVal : i - (13 : ℕ) = p.val := congrArg Fin.val hEq
        exact Or.inr (by omega)
      · rw [List.getD_eq_default _ _ (by rw [hx7Len]; omega)] at hi
        exact Bool.noConfusion hi
  have hOutGe : (27 : ℕ) ≤ C.output := by
    by_contra hlt27
    have hlt27 : C.output < (27 : ℕ) := Nat.lt_of_not_ge hlt27
    rcases Nat.lt_or_ge C.output (26 : ℕ) with hlt26 | hEq26
    · have h0 : (C.gates.foldl step (x10 (x7 (0 : Fin (13 : ℕ)) (0 : Fin (13 : ℕ))))).getD C.output false = true :=
        hDiagTrue (0 : Fin (13 : ℕ))
      rw [hPref C.gates _ C.output (by rw [hx10Len]; exact hlt27)] at h0
      dsimp only [x10] at h0
      rw [List.getD_append _ _ _ _ (by rw [hx7Len]; exact hlt26)] at h0
      have h1 : (C.gates.foldl step (x10 (x7 (1 : Fin (13 : ℕ)) (1 : Fin (13 : ℕ))))).getD C.output false = true :=
        hDiagTrue (1 : Fin (13 : ℕ))
      rw [hPref C.gates _ C.output (by rw [hx10Len]; exact hlt27)] at h1
      dsimp only [x10] at h1
      rw [List.getD_append _ _ _ _ (by rw [hx7Len]; exact hlt26)] at h1
      have hc0 := hPairHit (0 : Fin (13 : ℕ)) C.output h0
      have hc1 := hPairHit (1 : Fin (13 : ℕ)) C.output h1
      omega
    · have hOut26 : C.output = (26 : ℕ) := by omega
      have hAnyTrue : ∀ (p : Fin (13 : ℕ)), ∃ a ∈ x2, a = p.val ∨ a = (13 : ℕ) + p.val := by
        intro p
        have hp : (C.gates.foldl step (x10 (x7 p p))).getD C.output false = true := hDiagTrue p
        rw [hPref C.gates _ C.output (by rw [hx10Len]; exact hlt27), hOut26] at hp
        dsimp only [x10] at hp
        rw [List.getD_append_right _ _ _ _ (by rw [hx7Len]), hx7Len, Nat.sub_self] at hp
        change x2.any (fun i => (x7 p p).getD i false) = true at hp
        rcases List.any_eq_true.mp hp with ⟨a, haMem, haTrue⟩
        exact ⟨a, haMem, hPairHit p a haTrue⟩
      rcases hAnyTrue (0 : Fin (13 : ℕ)) with ⟨a0, ha0Mem, ha0Val⟩
      rcases hAnyTrue (1 : Fin (13 : ℕ)) with ⟨a1, ha1Mem, ha1Val⟩
      rcases hAnyTrue (2 : Fin (13 : ℕ)) with ⟨a2, ha2Mem, ha2Val⟩
      rcases List.mem_iff_get.mp ha0Mem with ⟨i0, hi0⟩
      rcases List.mem_iff_get.mp ha1Mem with ⟨i1, hi1⟩
      rcases List.mem_iff_get.mp ha2Mem with ⟨i2, hi2⟩
      have hPigeon : i0.val = i1.val ∨ i0.val = i2.val ∨ i1.val = i2.val := by
        have h0lt : i0.val < (2 : ℕ) := lt_of_lt_of_le i0.isLt hx2Len
        have h1lt : i1.val < (2 : ℕ) := lt_of_lt_of_le i1.isLt hx2Len
        have h2lt : i2.val < (2 : ℕ) := lt_of_lt_of_le i2.isLt hx2Len
        omega
      rcases hPigeon with h01 | h02 | h12
      · have heq : a0 = a1 := (hi0.symm.trans (congrArg x2.get (Fin.ext h01))).trans hi1
        omega
      · have heq : a0 = a2 := (hi0.symm.trans (congrArg x2.get (Fin.ext h02))).trans hi2
        omega
      · have heq : a1 = a2 := (hi1.symm.trans (congrArg x2.get (Fin.ext h12))).trans hi2
        omega
  have hkLt : C.output - (27 : ℕ) < C.gates.length := by
    change C.output < (27 : ℕ) + C.gates.length at hOutLt
    omega
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (27 : ℕ)) = C.gates[C.output - (27 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  rcases (hMono (C.gates[C.output - (27 : ℕ)]'hkLt) (List.getElem_mem hkLt)).1 with hAnd | hOr
  · exact hOutAnd C x2 hx2Len hMono ⟨hOutGe, hOutLt⟩ ⟨hkLt, by rw [hga]; exact hAnd⟩ hRB hInc hQuad hNoAA hLastAnd
  · exact hOutOr C x2 hx2Len hMono ⟨hOutGe, hOutLt⟩ ⟨hkLt, by rw [hga]; exact hOr⟩ hRB hInc hQuad hNoAA hLastAnd
