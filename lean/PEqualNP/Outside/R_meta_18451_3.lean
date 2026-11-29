import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18451_3
    (hLineSide :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (∃ (x3 : Fin x1.gates.length), (x1.gates.get x3).op = PEqualNP.CircuitLowerBounds.GateOp.and) →
        PEqualNP.GenericRejection.ComputesIncidence PEqualNP.HeptadCover.singerLines3 x1 →
        PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x1 (2 : ℕ) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.or →
        (26 : ℕ) ≤ x1.output ∧ x1.output < (26 : ℕ) + x1.size →
        (64 : ℕ) ≤ x1.size)
    (hPointSide :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (∃ (x3 : Fin x1.gates.length), (x1.gates.get x3).op = PEqualNP.CircuitLowerBounds.GateOp.and) →
        PEqualNP.GenericRejection.ComputesIncidence PEqualNP.HeptadCover.singerLines3 x1 →
        PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.range (13 : ℕ)) x1 (2 : ℕ) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.or →
        (26 : ℕ) ≤ x1.output ∧ x1.output < (26 : ℕ) + x1.size →
        (64 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x1 → (∃ (x3 : Fin x1.gates.length), (x1.gates.get x3).op = PEqualNP.CircuitLowerBounds.GateOp.and) → PEqualNP.GenericRejection.ComputesIncidence PEqualNP.HeptadCover.singerLines3 x1 → PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x1 (2 : ℕ) ∨ PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.range (13 : ℕ)) x1 (2 : ℕ) → (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.or → (64 : ℕ) ≤ x1.size := by
  intro C hMono hHasAnd hComp hDeg hLastOr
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
  have hIncLen : ∀ (X Y : Finset (Fin (13 : ℕ))),
      (PEqualNP.GenericRejection.incidenceInput X Y).length = (26 : ℕ) := by
    intro X Y
    change (List.ofFn (fun p : Fin (13 : ℕ) => decide (p ∈ X)) ++ List.ofFn (fun l : Fin (13 : ℕ) => decide (l ∈ Y))).length = (26 : ℕ)
    rw [List.length_append, List.length_ofFn, List.length_ofFn]
  have h00True : PEqualNP.GenericRejection.incidenceFun PEqualNP.HeptadCover.singerLines3 {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))} = true := by
    decide
  have hTrue : C.eval (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}) = true := by
    rw [hComp {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}, h00True]
  have hOutLt : C.output < (26 : ℕ) + C.size := by
    by_contra hge
    have hge : (26 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD C.output false = true := hTrue
    have hl : (C.gates.foldl step (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).length = (26 : ℕ) + C.size := by
      rw [hLen, hIncLen]
      rfl
    have hdf : (C.gates.foldl step (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hOutGe : (26 : ℕ) ≤ C.output := by
    by_contra hlt
    have hlt : C.output < (26 : ℕ) := Nat.lt_of_not_ge hlt
    let e13 : Finset (Fin (13 : ℕ)) := ∅
    rcases Nat.lt_or_ge C.output (13 : ℕ) with hlo | hhi
    · let p0 : Fin (13 : ℕ) := ⟨C.output, hlo⟩
      have hFunF : PEqualNP.GenericRejection.incidenceFun PEqualNP.HeptadCover.singerLines3 {p0} e13 = false :=
        decide_eq_false (by rintro ⟨_, _, l, hl, _⟩; exact Finset.notMem_empty l hl)
      have hev : (C.gates.foldl step (PEqualNP.GenericRejection.incidenceInput {p0} e13)).getD C.output false = false := by
        change C.eval (PEqualNP.GenericRejection.incidenceInput {p0} e13) = false
        rw [hComp {p0} e13, hFunF]
      rw [hPref C.gates (PEqualNP.GenericRejection.incidenceInput {p0} e13) C.output (by rw [hIncLen]; exact hlt)] at hev
      change (List.ofFn (fun p : Fin (13 : ℕ) => decide (p ∈ ({p0} : Finset (Fin (13 : ℕ))))) ++ List.ofFn (fun l : Fin (13 : ℕ) => decide (l ∈ e13))).getD C.output false = false at hev
      rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact hlo)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlo, ↓reduceDIte, Option.getD_some] at hev
      have hmem : decide (p0 ∈ ({p0} : Finset (Fin (13 : ℕ)))) = true :=
        decide_eq_true (Finset.mem_singleton.mpr rfl)
      rw [hmem] at hev
      exact Bool.noConfusion hev
    · let l0 : Fin (13 : ℕ) := ⟨C.output - (13 : ℕ), by omega⟩
      have hFunF : PEqualNP.GenericRejection.incidenceFun PEqualNP.HeptadCover.singerLines3 e13 {l0} = false :=
        decide_eq_false (by rintro ⟨p, hp, _⟩; exact Finset.notMem_empty p hp)
      have hev : (C.gates.foldl step (PEqualNP.GenericRejection.incidenceInput e13 {l0})).getD C.output false = false := by
        change C.eval (PEqualNP.GenericRejection.incidenceInput e13 {l0}) = false
        rw [hComp e13 {l0}, hFunF]
      rw [hPref C.gates (PEqualNP.GenericRejection.incidenceInput e13 {l0}) C.output (by rw [hIncLen]; exact hlt)] at hev
      change (List.ofFn (fun p : Fin (13 : ℕ) => decide (p ∈ e13)) ++ List.ofFn (fun l : Fin (13 : ℕ) => decide (l ∈ ({l0} : Finset (Fin (13 : ℕ)))))).getD C.output false = false at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_ofFn]; exact hhi)] at hev
      rw [List.length_ofFn, List.getElem?_ofFn] at hev
      have hsubLt : C.output - (13 : ℕ) < (13 : ℕ) := by omega
      simp only [hsubLt, ↓reduceDIte, Option.getD_some] at hev
      have hmem : decide (l0 ∈ ({l0} : Finset (Fin (13 : ℕ)))) = true :=
        decide_eq_true (Finset.mem_singleton.mpr rfl)
      rw [hmem] at hev
      exact Bool.noConfusion hev
  rcases hDeg with hLine | hPoint
  · exact hLineSide C hMono hHasAnd hComp hLine hLastOr ⟨hOutGe, hOutLt⟩
  · exact hPointSide C hMono hHasAnd hComp hPoint hLastOr ⟨hOutGe, hOutLt⟩
