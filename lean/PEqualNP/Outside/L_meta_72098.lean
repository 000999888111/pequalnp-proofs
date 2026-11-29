import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72098 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609900 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩
    ]
    output := 24
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
