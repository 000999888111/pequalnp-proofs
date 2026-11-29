import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74255 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080997 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩
    ]
    output := 24
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
