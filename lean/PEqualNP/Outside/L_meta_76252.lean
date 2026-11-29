import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76252 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36652103729 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 24]⟩
    ]
    output := 25
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
