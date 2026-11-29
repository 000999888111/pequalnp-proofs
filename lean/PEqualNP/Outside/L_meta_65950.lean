import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65950 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20426977 (5 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [21, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [22, 19] }], output := 23 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
