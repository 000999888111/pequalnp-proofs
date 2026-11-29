import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67792

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 21] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [20, 22] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [24, 25] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [23, 26] }], output := 27 }

end PEqualNP.Outside.L_meta_67792

theorem PEqualNP.Outside.L_meta_67792 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8794013610 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67792.witness, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_67792.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
