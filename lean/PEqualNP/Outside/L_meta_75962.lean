import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75962 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41591281338 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 29]⟩
    ]
    output := 30
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
