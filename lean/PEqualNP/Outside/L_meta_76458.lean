import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76458 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64200970722 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 29]⟩
    ]
    output := 30
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
