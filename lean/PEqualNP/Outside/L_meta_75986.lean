import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75986 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18135772049 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [23, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 24]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 26]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 28]⟩
    ]
    output := 29
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
