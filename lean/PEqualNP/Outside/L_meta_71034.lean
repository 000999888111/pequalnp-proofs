import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_71034 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52986840337 (6 * i.val + j.val)) C := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [16, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [17, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [19, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [20, 18] }], output := 21 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
