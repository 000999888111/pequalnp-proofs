import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74880 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080741 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [19]⟩
    ]
    output := 20
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
