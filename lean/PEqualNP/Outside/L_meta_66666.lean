import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66666 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54583244936 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 22]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 24]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 25]⟩
  ], 30⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide
  · decide
  · decide
