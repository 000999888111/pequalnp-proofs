import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_79896 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31802354810 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 27]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 28]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 30]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [31, 32]⟩
    ]
    output := 33
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
