import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72837 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607781 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩
    ]
    output := 24
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
