import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76087 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34835930297 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩
    ]
    output := 28
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
