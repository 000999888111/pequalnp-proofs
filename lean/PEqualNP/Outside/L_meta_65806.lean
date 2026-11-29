import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65806 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20396461 (5 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [17, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [19, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [20, 16] }], output := 21 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
