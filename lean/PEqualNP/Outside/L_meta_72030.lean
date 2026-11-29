import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72030 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607750 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 23]⟩
    ]
    output := 24
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
