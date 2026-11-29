import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17521_3
    (hLastAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.output + (1 : ℕ) = (26 : ℕ) + x1.size →
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 →
        PEqualNP.ReadTwo.isAnd x1 (x1.size - (1 : ℕ)) →
        (∀ (x4 : Fin (26 : ℕ) → Bool), x1.eval (List.ofFn x4) = Bool.true ↔ ∃ (x5 : Fin (13 : ℕ)) (x6 : Fin (13 : ℕ)), (x5 = x6 ∨ x5 = x6 + (1 : Fin (13 : ℕ)) ∨ x5 = x6 + (3 : Fin (13 : ℕ)) ∨ x5 = x6 + (9 : Fin (13 : ℕ))) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 (Fin.castAdd (13 : ℕ) x5) = Bool.true ∧ x4 (Fin.natAdd (13 : ℕ) x6) = Bool.true) →
        (1 : ℕ) ≤ x1.size →
        (59 : ℕ) ≤ x1.size)
    (hLastOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.output + (1 : ℕ) = (26 : ℕ) + x1.size →
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 →
        PEqualNP.ReadTwo.isOr x1 (x1.size - (1 : ℕ)) →
        (∀ (x4 : Fin (26 : ℕ) → Bool), x1.eval (List.ofFn x4) = Bool.true ↔ ∃ (x5 : Fin (13 : ℕ)) (x6 : Fin (13 : ℕ)), (x5 = x6 ∨ x5 = x6 + (1 : Fin (13 : ℕ)) ∨ x5 = x6 + (3 : Fin (13 : ℕ)) ∨ x5 = x6 + (9 : Fin (13 : ℕ))) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 (Fin.castAdd (13 : ℕ) x5) = Bool.true ∧ x4 (Fin.natAdd (13 : ℕ) x6) = Bool.true) →
        (1 : ℕ) ≤ x1.size →
        (59 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), (26 : ℕ) ≤ x1.output → PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 → (∀ (x4 : Fin (26 : ℕ) → Bool), x1.eval (List.ofFn x4) = Bool.true ↔ ∃ (x5 : Fin (13 : ℕ)) (x6 : Fin (13 : ℕ)), (x5 = x6 ∨ x5 = x6 + (1 : Fin (13 : ℕ)) ∨ x5 = x6 + (3 : Fin (13 : ℕ)) ∨ x5 = x6 + (9 : Fin (13 : ℕ))) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 (Fin.castAdd (13 : ℕ) x5) = Bool.true ∧ x4 (Fin.natAdd (13 : ℕ) x6) = Bool.true) → (1 : ℕ) ≤ x1.size → (59 : ℕ) ≤ x1.size := by
  intro C hOutGe hAO hSpec hSz1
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
  let f11 : Fin (26 : ℕ) → Bool := fun i => decide (i = Fin.castAdd (13 : ℕ) (1 : Fin (13 : ℕ)) ∨ i = Fin.natAdd (13 : ℕ) (1 : Fin (13 : ℕ)))
  have hCf11 : C.eval (List.ofFn f11) = true :=
    (hSpec f11).mpr ⟨(1 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), Or.inl rfl, by decide, by decide, by decide⟩
  have hOutLt : C.output < (26 : ℕ) + C.size := by
    by_contra hge
    have hge : (26 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (List.ofFn f11)).getD C.output false = true := hCf11
    have hl : (C.gates.foldl step (List.ofFn f11)).length = (26 : ℕ) + C.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (C.gates.foldl step (List.ofFn f11)).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  let k : ℕ := C.output - (26 : ℕ) + (1 : ℕ)
  have hkLe : k ≤ C.gates.length := by
    change C.output < (26 : ℕ) + C.gates.length at hOutLt
    dsimp only [k]
    omega
  let C' : PEqualNP.CircuitLowerBounds.Circuit := { gates := C.gates.take k, output := C.output }
  have hSzC' : C'.size = k := by
    change (C.gates.take k).length = k
    rw [List.length_take, Nat.min_eq_left hkLe]
  have hOutEq : C'.output + (1 : ℕ) = (26 : ℕ) + C'.size := by
    rw [hSzC']
    change C.output + (1 : ℕ) = (26 : ℕ) + (C.output - (26 : ℕ) + (1 : ℕ))
    omega
  have hAO' : PEqualNP.TopForm.IsAO2 (26 : ℕ) C' := by
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      exact hAO.1 g (List.mem_of_mem_take hg)
    · intro j hj i hi
      have hjk : j < k := by
        have hlen : C'.gates.length = k := hSzC'
        omega
      have hjC : j < C.gates.length := by omega
      have hg1 : PEqualNP.MetaComplexity.NestedCover.gateAt C' j = C'.gates[j]'hj :=
        List.getD_eq_getElem _ _ hj
      have hg2 : PEqualNP.MetaComplexity.NestedCover.gateAt C j = C.gates[j]'hjC :=
        List.getD_eq_getElem _ _ hjC
      have hge : C'.gates[j]'hj = C.gates[j]'hjC := List.getElem_take
      rw [hg1, hge, ← hg2] at hi
      exact hAO.2.1 j hjC i hi
    · intro g hg
      exact hAO.2.2 g (List.mem_of_mem_take hg)
  have hEvalEq : ∀ (f : Fin (26 : ℕ) → Bool), C'.eval (List.ofFn f) = C.eval (List.ofFn f) := by
    intro f
    have hl : ((C.gates.take k).foldl step (List.ofFn f)).length = (26 : ℕ) + k := by
      rw [hLen, List.length_ofFn, List.length_take, Nat.min_eq_left hkLe]
    have hR : C.gates.foldl step (List.ofFn f) = (C.gates.drop k).foldl step ((C.gates.take k).foldl step (List.ofFn f)) := by
      rw [← List.foldl_append, List.take_append_drop]
    change ((C.gates.take k).foldl step (List.ofFn f)).getD C.output false = (C.gates.foldl step (List.ofFn f)).getD C.output false
    rw [hR]
    exact (hPref (C.gates.drop k) ((C.gates.take k).foldl step (List.ofFn f)) C.output (by rw [hl]; dsimp only [k]; omega)).symm
  have hSpec' : ∀ (x4 : Fin (26 : ℕ) → Bool), C'.eval (List.ofFn x4) = Bool.true ↔ ∃ (x5 : Fin (13 : ℕ)) (x6 : Fin (13 : ℕ)), (x5 = x6 ∨ x5 = x6 + (1 : Fin (13 : ℕ)) ∨ x5 = x6 + (3 : Fin (13 : ℕ)) ∨ x5 = x6 + (9 : Fin (13 : ℕ))) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 (Fin.castAdd (13 : ℕ) x5) = Bool.true ∧ x4 (Fin.natAdd (13 : ℕ) x6) = Bool.true := by
    intro f
    rw [hEvalEq f]
    exact hSpec f
  have hSz1' : (1 : ℕ) ≤ C'.size := by
    rw [hSzC']
    dsimp only [k]
    omega
  have hLastLt : C'.size - (1 : ℕ) < C'.gates.length := by
    change C'.size - (1 : ℕ) < C'.size
    omega
  have hgaLast : PEqualNP.MetaComplexity.NestedCover.gateAt C' (C'.size - (1 : ℕ)) = C'.gates[C'.size - (1 : ℕ)]'hLastLt :=
    List.getD_eq_getElem _ _ hLastLt
  have hGe59 : (59 : ℕ) ≤ C'.size := by
    rcases hAO'.1 (C'.gates[C'.size - (1 : ℕ)]'hLastLt) (List.getElem_mem hLastLt) with hAnd | hOr
    · exact hLastAnd C' hOutEq hAO' ⟨hLastLt, by rw [hgaLast]; exact hAnd⟩ hSpec' hSz1'
    · exact hLastOr C' hOutEq hAO' ⟨hLastLt, by rw [hgaLast]; exact hOr⟩ hSpec' hSz1'
  change (59 : ℕ) ≤ C.gates.length
  omega
