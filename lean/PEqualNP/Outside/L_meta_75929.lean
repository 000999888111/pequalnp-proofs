import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75929 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66468878635 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [23, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 21]⟩
    ]
    output := 26
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
