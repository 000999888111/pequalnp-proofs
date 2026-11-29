import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63018 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770017 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩
    ]
    output := 22
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
