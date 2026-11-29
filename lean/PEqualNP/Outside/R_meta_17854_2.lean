import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17854_2
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (26 : ℕ) ≤ x1.output ∧ PEqualNP.ReadTwo.isAnd x1 (x1.output - (26 : ℕ)) →
        PEqualNP.GenericRejection.ComputesIncidence PEqualNP.HeptadCover.singerLines3 x1 →
        PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x1 (2 : ℕ) ∨ PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.range (13 : ℕ)) x1 (2 : ℕ) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (64 : ℕ) ≤ x1.size)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (26 : ℕ) ≤ x1.output ∧ PEqualNP.ReadTwo.isOr x1 (x1.output - (26 : ℕ)) →
        PEqualNP.GenericRejection.ComputesIncidence PEqualNP.HeptadCover.singerLines3 x1 →
        PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x1 (2 : ℕ) ∨ PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.range (13 : ℕ)) x1 (2 : ℕ) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (64 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x1 → PEqualNP.GenericRejection.ComputesIncidence PEqualNP.HeptadCover.singerLines3 x1 → PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.Ico (13 : ℕ) (26 : ℕ)) x1 (2 : ℕ) ∨ PEqualNP.CircuitLowerBounds.HasLineDegree (26 : ℕ) (Finset.range (13 : ℕ)) x1 (2 : ℕ) → (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and → (64 : ℕ) ≤ x1.size := by
  intro C hMono hComp hDeg hLast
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
  have hIncLen : ∀ (X Y : Finset (Fin (13 : ℕ))), (PEqualNP.GenericRejection.incidenceInput X Y).length = (26 : ℕ) := by
    intro X Y
    change (List.ofFn (fun p : Fin (13 : ℕ) => decide (p ∈ X)) ++ List.ofFn (fun l : Fin (13 : ℕ) => decide (l ∈ Y))).length = (26 : ℕ)
    rw [List.length_append, List.length_ofFn, List.length_ofFn]
  have hC00 : C.eval (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}) = true := by
    rw [hComp {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}]
    change decide (∃ p ∈ ({(0 : Fin (13 : ℕ))} : Finset (Fin (13 : ℕ))), ∃ l ∈ ({(0 : Fin (13 : ℕ))} : Finset (Fin (13 : ℕ))), p ∈ PEqualNP.HeptadCover.singerLines3 l) = true
    exact decide_eq_true ⟨(0 : Fin (13 : ℕ)), Finset.mem_singleton_self _, (0 : Fin (13 : ℕ)), Finset.mem_singleton_self _, by decide⟩
  have hOutLt : C.output < (26 : ℕ) + C.size := by
    by_contra hge
    have hge : (26 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD C.output false = true := hC00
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
    by_cases h13 : C.output < (13 : ℕ)
    · let p0 : Fin (13 : ℕ) := ⟨C.output, h13⟩
      let e13 : Finset (Fin (13 : ℕ)) := ∅
      have hCF : C.eval (PEqualNP.GenericRejection.incidenceInput {p0} e13) = false := by
        rw [hComp {p0} e13]
        change decide (∃ p ∈ ({p0} : Finset (Fin (13 : ℕ))), ∃ l ∈ (∅ : Finset (Fin (13 : ℕ))), p ∈ PEqualNP.HeptadCover.singerLines3 l) = false
        exact decide_eq_false (fun h => by rcases h with ⟨_, _, l, hl, _⟩; exact Finset.notMem_empty l hl)
      have hev : (C.gates.foldl step (PEqualNP.GenericRejection.incidenceInput {p0} e13)).getD C.output false = false := hCF
      rw [hPref C.gates (PEqualNP.GenericRejection.incidenceInput {p0} e13) C.output (by rw [hIncLen]; exact hlt)] at hev
      change (List.ofFn (fun p : Fin (13 : ℕ) => decide (p ∈ ({p0} : Finset (Fin (13 : ℕ))))) ++ List.ofFn (fun l : Fin (13 : ℕ) => decide (l ∈ (∅ : Finset (Fin (13 : ℕ)))))).getD C.output false = false at hev
      rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact h13)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [h13, ↓reduceDIte, Option.getD_some] at hev
      change decide (p0 ∈ ({p0} : Finset (Fin (13 : ℕ)))) = false at hev
      rw [decide_eq_true (Finset.mem_singleton_self p0)] at hev
      exact Bool.noConfusion hev
    · have hge13 : (13 : ℕ) ≤ C.output := Nat.le_of_not_lt h13
      have hsub : C.output - (13 : ℕ) < (13 : ℕ) := by omega
      let l0 : Fin (13 : ℕ) := ⟨C.output - (13 : ℕ), hsub⟩
      let e13 : Finset (Fin (13 : ℕ)) := ∅
      have hCF : C.eval (PEqualNP.GenericRejection.incidenceInput e13 {l0}) = false := by
        rw [hComp e13 {l0}]
        change decide (∃ p ∈ (∅ : Finset (Fin (13 : ℕ))), ∃ l ∈ ({l0} : Finset (Fin (13 : ℕ))), p ∈ PEqualNP.HeptadCover.singerLines3 l) = false
        exact decide_eq_false (fun h => by rcases h with ⟨p, hp, _⟩; exact Finset.notMem_empty p hp)
      have hev : (C.gates.foldl step (PEqualNP.GenericRejection.incidenceInput e13 {l0})).getD C.output false = false := hCF
      rw [hPref C.gates (PEqualNP.GenericRejection.incidenceInput e13 {l0}) C.output (by rw [hIncLen]; exact hlt)] at hev
      change (List.ofFn (fun p : Fin (13 : ℕ) => decide (p ∈ (∅ : Finset (Fin (13 : ℕ))))) ++ List.ofFn (fun l : Fin (13 : ℕ) => decide (l ∈ ({l0} : Finset (Fin (13 : ℕ)))))).getD C.output false = false at hev
      rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; exact hge13), List.length_ofFn] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hsub, ↓reduceDIte, Option.getD_some] at hev
      change decide (l0 ∈ ({l0} : Finset (Fin (13 : ℕ)))) = false at hev
      rw [decide_eq_true (Finset.mem_singleton_self l0)] at hev
      exact Bool.noConfusion hev
  have hkLt : C.output - (26 : ℕ) < C.gates.length := by
    change C.output < (26 : ℕ) + C.gates.length at hOutLt
    omega
  have hgaOut : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (26 : ℕ)) = C.gates[C.output - (26 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  rcases (hMono (C.gates[C.output - (26 : ℕ)]'hkLt) (List.getElem_mem hkLt)).1 with hAnd | hOr
  · exact hOutAnd C hMono ⟨hOutGe, hkLt, by rw [hgaOut]; exact hAnd⟩ hComp hDeg hLast
  · exact hOutOr C hMono ⟨hOutGe, hkLt, by rw [hgaOut]; exact hOr⟩ hComp hDeg hLast
