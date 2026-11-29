import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76034 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63883697360 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [23, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 26]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 28]⟩
    ]
    output := 29
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
