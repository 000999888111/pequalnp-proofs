import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_79956 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13346512992 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 24]⟩
    ]
    output := 25
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
