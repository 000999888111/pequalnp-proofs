import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76009 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65905974875 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩
    ]
    output := 28
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
