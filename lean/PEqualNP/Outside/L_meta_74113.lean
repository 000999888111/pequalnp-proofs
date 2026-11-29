import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74113 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983751 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 24]⟩
    ]
    output := 25
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
