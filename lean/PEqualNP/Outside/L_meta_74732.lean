import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74732 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983649 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩
    ]
    output := 19
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
