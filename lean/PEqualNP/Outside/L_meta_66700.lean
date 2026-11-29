import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66700

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 2] }, { op := GateOp.or, inputs := [8, 10] }, { op := GateOp.and, inputs := [12, 13] }, { op := GateOp.or, inputs := [3, 4] }, { op := GateOp.or, inputs := [9, 11] }, { op := GateOp.and, inputs := [15, 16] }, { op := GateOp.or, inputs := [0, 3] }, { op := GateOp.or, inputs := [7, 11] }, { op := GateOp.and, inputs := [18, 19] }, { op := GateOp.or, inputs := [0, 1] }, { op := GateOp.or, inputs := [21, 5] }, { op := GateOp.and, inputs := [22, 6] }, { op := GateOp.and, inputs := [2, 7] }, { op := GateOp.and, inputs := [3, 10] }, { op := GateOp.and, inputs := [5, 9] }, { op := GateOp.or, inputs := [14, 17] }, { op := GateOp.or, inputs := [20, 23] }, { op := GateOp.or, inputs := [24, 25] }, { op := GateOp.or, inputs := [26, 27] }, { op := GateOp.or, inputs := [28, 29] }, { op := GateOp.or, inputs := [30, 31] }],
    output := 32 }

end PEqualNP.Outside.L_meta_66700

theorem PEqualNP.Outside.L_meta_66700 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10350060899 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66700.W, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_66700.W, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
