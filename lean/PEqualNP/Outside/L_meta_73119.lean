import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73119 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22660583 (5 * i.val + j.val)) C) := by
  refine ⟨{
    gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩
    ]
    output := 22
  }, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
