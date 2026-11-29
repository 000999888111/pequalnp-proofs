import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80442 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8729710586 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 23]⟩
    ]
    output := 24
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
