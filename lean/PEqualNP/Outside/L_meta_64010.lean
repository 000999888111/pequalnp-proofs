import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64010 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17276001 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 17]⟩
  ], 21⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide
  · decide
  · decide
