import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75921 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20633632345 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩
    ]
    output := 28
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
