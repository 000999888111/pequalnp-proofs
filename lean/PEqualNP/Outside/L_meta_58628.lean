import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58628 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409270 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0,4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1,5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4,5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0,6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0,7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2,7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1,8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3,11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9,11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13,14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15,16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12,17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6,18] }], output := 19 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
