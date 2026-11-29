import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8427_3
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.size ≤ (27 : ℕ) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (14 : ℕ) ≤ x1.output ∧ PEqualNP.ReadTwo.isAnd x1 (x1.output - (14 : ℕ)) →
        (∀ x4 ∈ x1.gates, x4.inputs.Nodup) →
        (have x5 : ℕ → ℕ → Fin (14 : ℕ) → Bool := fun (x5 x6 : ℕ) (x7 : Fin (14 : ℕ)) => x5.testBit (↑x7 / (7 : ℕ) * (7 : ℕ) + (↑x7 % (7 : ℕ) + x6) % (7 : ℕ));
          ∀ x6 < (7 : ℕ), (∀ x8 ∈ [(129 : ℕ), (130 : ℕ), (136 : ℕ)], x1.eval (List.ofFn (x5 x8 x6)) = Bool.true) ∧ ∀ x8 ∈ [(127 : ℕ), (244 : ℕ), (480 : ℕ), (720 : ℕ), (1188 : ℕ), (3008 : ℕ), (16256 : ℕ)], x1.eval (List.ofFn (x5 x8 x6)) = Bool.false) →
        have x6 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (x6 : ℕ) (x7 x8 : Fin (14 : ℕ)) => PEqualNP.EdgeOwnership.gateVal (14 : ℕ) x1 x6 (PEqualNP.EdgeOwnership.pairInput x7 x8);
        have x7 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;
        have x8 : Fin (14 : ℕ) → ℕ → Prop := fun (x8 : Fin (14 : ℕ)) (x9 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x9).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ x7 x9 (x1.output - (14 : ℕ)) ∧ x6 x9 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ ∀ (x10 : Fin (2 : ℕ)), PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 (PEqualNP.TopForm.opnd x1 x9 x10) (PEqualNP.EdgeOwnership.pairInput x8 x8) = Bool.false;
        ∀ (x9 x10 : ℕ), x9 ≠ x10 → ¬x7 x9 x10 → ¬x7 x10 x9 → x8 (0 : Fin (14 : ℕ)) x9 → x8 (7 : Fin (14 : ℕ)) x10 → x6 x9 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false ∧ x6 x10 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.size ≤ (27 : ℕ) →
        PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →
        (14 : ℕ) ≤ x1.output ∧ PEqualNP.ReadTwo.isOr x1 (x1.output - (14 : ℕ)) →
        (∀ x4 ∈ x1.gates, x4.inputs.Nodup) →
        (have x5 : ℕ → ℕ → Fin (14 : ℕ) → Bool := fun (x5 x6 : ℕ) (x7 : Fin (14 : ℕ)) => x5.testBit (↑x7 / (7 : ℕ) * (7 : ℕ) + (↑x7 % (7 : ℕ) + x6) % (7 : ℕ));
          ∀ x6 < (7 : ℕ), (∀ x8 ∈ [(129 : ℕ), (130 : ℕ), (136 : ℕ)], x1.eval (List.ofFn (x5 x8 x6)) = Bool.true) ∧ ∀ x8 ∈ [(127 : ℕ), (244 : ℕ), (480 : ℕ), (720 : ℕ), (1188 : ℕ), (3008 : ℕ), (16256 : ℕ)], x1.eval (List.ofFn (x5 x8 x6)) = Bool.false) →
        have x6 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (x6 : ℕ) (x7 x8 : Fin (14 : ℕ)) => PEqualNP.EdgeOwnership.gateVal (14 : ℕ) x1 x6 (PEqualNP.EdgeOwnership.pairInput x7 x8);
        have x7 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;
        have x8 : Fin (14 : ℕ) → ℕ → Prop := fun (x8 : Fin (14 : ℕ)) (x9 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x9).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ x7 x9 (x1.output - (14 : ℕ)) ∧ x6 x9 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ ∀ (x10 : Fin (2 : ℕ)), PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 (PEqualNP.TopForm.opnd x1 x9 x10) (PEqualNP.EdgeOwnership.pairInput x8 x8) = Bool.false;
        ∀ (x9 x10 : ℕ), x9 ≠ x10 → ¬x7 x9 x10 → ¬x7 x10 x9 → x8 (0 : Fin (14 : ℕ)) x9 → x8 (7 : Fin (14 : ℕ)) x10 → x6 x9 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false ∧ x6 x10 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   x1.size ≤ (27 : ℕ) →     PEqualNP.TopForm.IsAO2 (14 : ℕ) x1 →       (∀ x4 ∈ x1.gates, x4.inputs.Nodup) →         (have x5 : ℕ → ℕ → Fin (14 : ℕ) → Bool := fun (x5 x6 : ℕ) (x7 : Fin (14 : ℕ)) => x5.testBit (↑x7 / (7 : ℕ) * (7 : ℕ) + (↑x7 % (7 : ℕ) + x6) % (7 : ℕ));           ∀ x6 < (7 : ℕ), (∀ x8 ∈ [(129 : ℕ), (130 : ℕ), (136 : ℕ)], x1.eval (List.ofFn (x5 x8 x6)) = Bool.true) ∧ ∀ x8 ∈ [(127 : ℕ), (244 : ℕ), (480 : ℕ), (720 : ℕ), (1188 : ℕ), (3008 : ℕ), (16256 : ℕ)], x1.eval (List.ofFn (x5 x8 x6)) = Bool.false) →           have x6 : ℕ → Fin (14 : ℕ) → Fin (14 : ℕ) → Bool := fun (x6 : ℕ) (x7 x8 : Fin (14 : ℕ)) => PEqualNP.EdgeOwnership.gateVal (14 : ℕ) x1 x6 (PEqualNP.EdgeOwnership.pairInput x7 x8);           have x7 : ℕ → ℕ → Prop := PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1;           have x8 : Fin (14 : ℕ) → ℕ → Prop := fun (x8 : Fin (14 : ℕ)) (x9 : ℕ) => (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x9).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ((14 : ℕ) + x9 = x1.output ∨ x7 x9 (x1.output - (14 : ℕ))) ∧ x6 x9 (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.true ∧ ∀ (x10 : Fin (2 : ℕ)), PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 (PEqualNP.TopForm.opnd x1 x9 x10) (PEqualNP.EdgeOwnership.pairInput x8 x8) = Bool.false;           ∀ (x9 x10 : ℕ), x9 ≠ x10 → ¬x7 x9 x10 → ¬x7 x10 x9 → x8 (0 : Fin (14 : ℕ)) x9 → x8 (7 : Fin (14 : ℕ)) x10 → x6 x9 (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ)) = Bool.false ∧ x6 x10 (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ)) = Bool.false := by
  intro C hSz hAO2 hNodup hEval x6 x7 x8 x9 x10 hne hnc1 hnc2 hx8_9 hx8_10
  let x5 : ℕ → ℕ → Fin (14 : ℕ) → Bool :=
    fun a s t => a.testBit (↑t / (7 : ℕ) * (7 : ℕ) + (↑t % (7 : ℕ) + s) % (7 : ℕ))
  let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
    fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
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
  have h0 := hEval (0 : ℕ) (by decide)
  have h129 : C.eval (List.ofFn (x5 (129 : ℕ) (0 : ℕ))) = true := h0.1 (129 : ℕ) (by decide)
  have h127 : C.eval (List.ofFn (x5 (127 : ℕ) (0 : ℕ))) = false := h0.2 (127 : ℕ) (by decide)
  have h16256 : C.eval (List.ofFn (x5 (16256 : ℕ) (0 : ℕ))) = false := h0.2 (16256 : ℕ) (by decide)
  have hOutLt : C.output < (14 : ℕ) + C.size := by
    by_contra hge
    have hge : (14 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (List.ofFn (x5 (129 : ℕ) (0 : ℕ)))).getD C.output false = true := h129
    have hl : (C.gates.foldl step (List.ofFn (x5 (129 : ℕ) (0 : ℕ)))).length = (14 : ℕ) + C.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (C.gates.foldl step (List.ofFn (x5 (129 : ℕ) (0 : ℕ)))).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hBit127 : ∀ (k : Fin (14 : ℕ)), (↑k : ℕ) < (7 : ℕ) → x5 (127 : ℕ) (0 : ℕ) k = true := by
    decide
  have hBit16256 : ∀ (k : Fin (14 : ℕ)), (7 : ℕ) ≤ (↑k : ℕ) → x5 (16256 : ℕ) (0 : ℕ) k = true := by
    decide
  have hOutGe : (14 : ℕ) ≤ C.output := by
    by_contra hlt
    have hlt : C.output < (14 : ℕ) := Nat.lt_of_not_ge hlt
    let w0 : Fin (14 : ℕ) := ⟨C.output, hlt⟩
    rcases Nat.lt_or_ge C.output (7 : ℕ) with hlo | hhi
    · have hev : (C.gates.foldl step (List.ofFn (x5 (127 : ℕ) (0 : ℕ)))).getD C.output false = false := h127
      rw [hPref C.gates (List.ofFn (x5 (127 : ℕ) (0 : ℕ))) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      have ht : x5 (127 : ℕ) (0 : ℕ) w0 = true := hBit127 w0 hlo
      rw [ht] at hev
      exact Bool.noConfusion hev
    · have hev : (C.gates.foldl step (List.ofFn (x5 (16256 : ℕ) (0 : ℕ)))).getD C.output false = false := h16256
      rw [hPref C.gates (List.ofFn (x5 (16256 : ℕ) (0 : ℕ))) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      have ht : x5 (16256 : ℕ) (0 : ℕ) w0 = true := hBit16256 w0 hhi
      rw [ht] at hev
      exact Bool.noConfusion hev
  have hkLt : C.output - (14 : ℕ) < C.gates.length := by
    change C.output < (14 : ℕ) + C.gates.length at hOutLt
    omega
  have hgaOut : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (14 : ℕ)) = C.gates[C.output - (14 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  have hCone9 : PEqualNP.EdgeOwnership.InCone (14 : ℕ) C x9 (C.output - (14 : ℕ)) := by
    rcases hx8_9.2.1 with hEq9 | hC9
    · rcases hx8_10.2.1 with hEq10 | hC10
      · exact False.elim (hne (by omega))
      · have hsub : C.output - (14 : ℕ) = x9 := by omega
        rw [hsub] at hC10
        exact False.elim (hnc2 hC10)
    · exact hC9
  have hCone10 : PEqualNP.EdgeOwnership.InCone (14 : ℕ) C x10 (C.output - (14 : ℕ)) := by
    rcases hx8_10.2.1 with hEq10 | hC10
    · have hsub : C.output - (14 : ℕ) = x10 := by omega
      rw [hsub] at hCone9
      exact False.elim (hnc1 hCone9)
    · exact hC10
  rcases hAO2.1 (C.gates[C.output - (14 : ℕ)]'hkLt) (List.getElem_mem hkLt) with hAnd | hOr
  · exact hOutAnd C hSz hAO2 ⟨hOutGe, hkLt, by rw [hgaOut]; exact hAnd⟩ hNodup hEval x9 x10 hne hnc1 hnc2
      ⟨hx8_9.1, hCone9, hx8_9.2.2⟩ ⟨hx8_10.1, hCone10, hx8_10.2.2⟩
  · exact hOutOr C hSz hAO2 ⟨hOutGe, hkLt, by rw [hgaOut]; exact hOr⟩ hNodup hEval x9 x10 hne hnc1 hnc2
      ⟨hx8_9.1, hCone9, hx8_9.2.2⟩ ⟨hx8_10.1, hCone10, hx8_10.2.2⟩
