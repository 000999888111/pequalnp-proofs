import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57636 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649006 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0,1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1,2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3,4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5,8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3,9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7,9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2,10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0,11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0,12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14,15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6,16] }], output := 17 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
