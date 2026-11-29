import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_79934 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52014494886 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 29]⟩
    ]
    output := 30
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
