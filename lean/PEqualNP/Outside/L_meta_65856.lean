import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65856 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20421665 (5 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [10, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [14, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [17, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 16] }], output := 19 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
