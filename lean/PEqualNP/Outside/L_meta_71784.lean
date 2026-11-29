import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_71784 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495779 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩
    ]
    output := 19
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
