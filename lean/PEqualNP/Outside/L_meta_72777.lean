import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72777 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563427 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 19]⟩
    ]
    output := 20
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
