import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_79892 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16411503656 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 29]⟩
    ]
    output := 30
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
