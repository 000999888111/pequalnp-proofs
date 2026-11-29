import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76082 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61449353165 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [24, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 29]⟩
    ]
    output := 30
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
