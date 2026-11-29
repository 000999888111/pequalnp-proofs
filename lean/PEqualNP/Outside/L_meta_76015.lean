import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76015 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9748474597 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 26]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 28]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 30]⟩
    ]
    output := 31
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
