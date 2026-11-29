import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74897 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080935 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [18]⟩
    ]
    output := 19
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
