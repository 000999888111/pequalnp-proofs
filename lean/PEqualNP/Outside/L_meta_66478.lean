import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66478 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56858618652 (6 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [16, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [21, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [11, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [19, 23] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [21, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [22, 26] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [18, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [17, 27] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [22, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [28, 30] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [24, 32] }], output := 33 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
