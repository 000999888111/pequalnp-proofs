import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_79938 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66466812060 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 26]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 28]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 30]⟩
    ]
    output := 31
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
