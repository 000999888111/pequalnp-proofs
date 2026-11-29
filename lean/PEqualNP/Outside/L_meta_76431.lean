import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76431 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8731014655 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 0]⟩
    ]
    output := 25
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
