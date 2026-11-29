import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80432 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56014482141 (6 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [20, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [18, 21] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 22] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [27, 25] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [28, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [24, 29] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 25] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [31, 30] }], output := 33 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
