import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74736 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983655 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [18]⟩
    ]
    output := 19
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
