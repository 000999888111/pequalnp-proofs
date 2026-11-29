import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75988 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62927110445 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [24, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 26]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 28]⟩
    ]
    output := 29
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
