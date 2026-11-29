import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_71094 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23088387152 (6 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [17, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 23] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [19, 21] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [25, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [18, 24] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [26, 27] }], output := 28 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
