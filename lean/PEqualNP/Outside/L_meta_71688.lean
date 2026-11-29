import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_71688 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20493671 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩
    ]
    output := 21
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
