import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_79970 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35735623648 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [24, 21]⟩
    ]
    output := 25
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
