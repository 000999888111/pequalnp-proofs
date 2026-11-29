import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74019 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25939439 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 20]⟩
  ], 23⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide
  · decide
  · decide
