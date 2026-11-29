import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75941 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30098867855 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 14]⟩
    ]
    output := 25
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
