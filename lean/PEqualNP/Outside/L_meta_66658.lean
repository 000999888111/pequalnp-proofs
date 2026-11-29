import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66658

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 4] }, { op := GateOp.or, inputs := [7, 10] }, { op := GateOp.or, inputs := [13, 11] }, { op := GateOp.and, inputs := [12, 14] }, { op := GateOp.or, inputs := [3, 5] }, { op := GateOp.or, inputs := [7, 8] }, { op := GateOp.and, inputs := [16, 17] }, { op := GateOp.or, inputs := [2, 5] }, { op := GateOp.or, inputs := [8, 11] }, { op := GateOp.and, inputs := [19, 20] }, { op := GateOp.and, inputs := [1, 8] }, { op := GateOp.or, inputs := [0, 3] }, { op := GateOp.and, inputs := [23, 9] }, { op := GateOp.and, inputs := [5, 6] }, { op := GateOp.or, inputs := [15, 18] }, { op := GateOp.or, inputs := [26, 21] }, { op := GateOp.or, inputs := [27, 22] }, { op := GateOp.or, inputs := [28, 24] }, { op := GateOp.or, inputs := [29, 25] }],
    output := 30 }

end PEqualNP.Outside.L_meta_66658

theorem PEqualNP.Outside.L_meta_66658 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42718609722 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66658.W, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_66658.W, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
