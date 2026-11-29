import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_79900 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14319357919 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩
    ]
    output := 24
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
