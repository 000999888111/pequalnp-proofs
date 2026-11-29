import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73037 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658337 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 14]⟩
    ]
    output := 20
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
