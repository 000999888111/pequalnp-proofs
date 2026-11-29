import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_79906 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 295767997 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩
    ]
    output := 26
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
