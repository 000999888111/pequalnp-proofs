import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66616 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66122031917 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 29]⟩
    ]
    output := 30
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
