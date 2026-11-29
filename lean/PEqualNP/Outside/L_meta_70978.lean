import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70978 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59028080724 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 22]⟩
  ], 27⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide
  · decide
  · decide
