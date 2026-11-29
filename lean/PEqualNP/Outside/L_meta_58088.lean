import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58088 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4312761 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3,4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0,6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1,7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2,8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1,9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0,10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2,11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8,11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5,13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12,14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9,16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6,17] }], output := 18 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
