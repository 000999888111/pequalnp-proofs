import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66916 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45240547305 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 22]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 24]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 2]⟩
  ], 29⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide
  · decide
  · decide
