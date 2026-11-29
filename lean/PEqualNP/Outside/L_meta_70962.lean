import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70962

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 22]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 24]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 26]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 27]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 28]⟩
  ], 29⟩

end PEqualNP.Outside.L_meta_70962

theorem PEqualNP.Outside.L_meta_70962 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16380445745 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_70962.witness, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_70962.witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide
  · decide +kernel
