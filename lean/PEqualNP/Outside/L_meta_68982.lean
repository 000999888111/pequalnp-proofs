import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68982

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 4] }, { op := GateOp.or, inputs := [12, 3] }, { op := GateOp.or, inputs := [13, 2] }, { op := GateOp.or, inputs := [12, 2] }, { op := GateOp.or, inputs := [15, 0] }, { op := GateOp.and, inputs := [14, 11] }, { op := GateOp.and, inputs := [16, 10] }, { op := GateOp.and, inputs := [13, 9] }, { op := GateOp.or, inputs := [6, 8] }, { op := GateOp.and, inputs := [5, 20] }, { op := GateOp.and, inputs := [0, 8] }, { op := GateOp.or, inputs := [1, 3] }, { op := GateOp.and, inputs := [23, 6] }, { op := GateOp.and, inputs := [2, 7] }, { op := GateOp.or, inputs := [17, 18] }, { op := GateOp.or, inputs := [26, 19] }, { op := GateOp.or, inputs := [27, 21] }, { op := GateOp.or, inputs := [28, 22] }, { op := GateOp.or, inputs := [29, 24] }, { op := GateOp.or, inputs := [30, 25] }],
    output := 31 }

end PEqualNP.Outside.L_meta_68982

theorem PEqualNP.Outside.L_meta_68982 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6319189588 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_68982.W, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_68982.W, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
