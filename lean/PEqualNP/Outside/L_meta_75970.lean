import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75970 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31507040031 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 24]⟩
    ]
    output := 25
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
