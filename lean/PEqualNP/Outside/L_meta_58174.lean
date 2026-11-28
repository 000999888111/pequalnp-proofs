import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58174 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491446 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3,4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4,5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1,7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1,7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0,8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9,10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9,10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2,12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2,12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13,15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11,16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6,17] }], output := 18 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
