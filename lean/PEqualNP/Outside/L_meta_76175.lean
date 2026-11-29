import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76175 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15178304125 (6 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 23]⟩
    ]
    output := 25
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
