import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66564 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34835930297 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 22]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 23]⟩
  ], 28⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide
  · decide
  · decide
