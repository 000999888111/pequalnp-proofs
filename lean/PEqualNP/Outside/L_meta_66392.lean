import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66392 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37906296015 (6 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [10, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [23, 24] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 22] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [21, 25] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [19, 27] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [26, 29] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [28, 30] }], output := 31 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
