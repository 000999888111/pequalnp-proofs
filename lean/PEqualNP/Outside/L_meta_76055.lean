import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76055 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42053722477 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [24, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 29]⟩
    ]
    output := 30
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
