import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74345 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742433 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 15]⟩
    ]
    output := 16
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
