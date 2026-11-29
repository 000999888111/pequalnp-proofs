import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76049 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60026977904 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [23, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩
    ]
    output := 28
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
