import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67696

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [17, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [19, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [20, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [23, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [16, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [21, 22] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [24, 25] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [26, 27] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [29, 28] }], output := 30 }

end PEqualNP.Outside.L_meta_67696

theorem PEqualNP.Outside.L_meta_67696 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66797120743 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67696.witness, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_67696.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
