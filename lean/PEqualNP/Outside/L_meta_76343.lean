import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76343 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62633647988 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 26]⟩
    ]
    output := 27
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
