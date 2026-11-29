import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67896 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41969071740 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 24]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 25]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 26]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [31, 27]⟩
  ], 32⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide
  · decide
  · decide
