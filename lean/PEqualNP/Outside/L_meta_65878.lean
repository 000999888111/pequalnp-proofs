import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65878 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20421797 (5 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [19, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [20, 17] }], output := 21 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
