import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66728 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8539834856 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 22]⟩
  ], 26⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide
  · decide
  · decide
