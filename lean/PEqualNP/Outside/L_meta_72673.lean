import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72673 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559174 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩
    ]
    output := 22
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
