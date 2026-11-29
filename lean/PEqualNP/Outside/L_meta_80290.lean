import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80290 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58297551372 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 12]⟩
    ]
    output := 26
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
