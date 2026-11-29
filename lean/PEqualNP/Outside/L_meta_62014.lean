import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62014

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [3, 9] }, { op := GateOp.or, inputs := [4, 11] }, { op := GateOp.and, inputs := [6, 12] }, { op := GateOp.or, inputs := [1, 5] }, { op := GateOp.or, inputs := [2, 7] }, { op := GateOp.or, inputs := [8, 16] }, { op := GateOp.or, inputs := [5, 13] }, { op := GateOp.and, inputs := [1, 13] }, { op := GateOp.or, inputs := [0, 12] }, { op := GateOp.or, inputs := [17, 18] }, { op := GateOp.or, inputs := [7, 19] }, { op := GateOp.or, inputs := [12, 19] }, { op := GateOp.or, inputs := [4, 22] }, { op := GateOp.or, inputs := [14, 21] }, { op := GateOp.or, inputs := [10, 24] }, { op := GateOp.or, inputs := [6, 10] }, { op := GateOp.or, inputs := [11, 15] }, { op := GateOp.or, inputs := [20, 23] }, { op := GateOp.or, inputs := [26, 27] }, { op := GateOp.and, inputs := [25, 29] }, { op := GateOp.and, inputs := [28, 30] }, { op := GateOp.or, inputs := [31, 32] }],
    output := 33 }

end PEqualNP.Outside.L_meta_62014

theorem PEqualNP.Outside.L_meta_62014 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29672377574 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_62014.W, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_62014.W, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
