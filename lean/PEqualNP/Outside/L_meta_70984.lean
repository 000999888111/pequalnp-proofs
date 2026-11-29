import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70984 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56019694822 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 22]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 23]⟩
  ], 27⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide
  · decide
  · decide
