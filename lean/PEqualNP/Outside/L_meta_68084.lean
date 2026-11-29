import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68084 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59024938094 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 22]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 24]⟩
  ], 28⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide
  · decide
  · decide
