import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66016 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20428004 (5 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [10, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [20, 21] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [18, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [23, 22] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 24] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [25, 19] }], output := 26 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
