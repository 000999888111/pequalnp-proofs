import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63780 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16233831 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 5]⟩
  ], 21⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide
  · decide
  · decide
