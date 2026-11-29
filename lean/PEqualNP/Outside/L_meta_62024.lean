import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62024

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [3, 11] }, { op := GateOp.or, inputs := [1, 4] }, { op := GateOp.or, inputs := [3, 9] }, { op := GateOp.or, inputs := [6, 10] }, { op := GateOp.or, inputs := [2, 8] }, { op := GateOp.or, inputs := [5, 11] }, { op := GateOp.or, inputs := [0, 3] }, { op := GateOp.or, inputs := [7, 12] }, { op := GateOp.or, inputs := [15, 18] }, { op := GateOp.or, inputs := [16, 17] }, { op := GateOp.or, inputs := [4, 5] }, { op := GateOp.or, inputs := [6, 14] }, { op := GateOp.and, inputs := [7, 16] }, { op := GateOp.or, inputs := [6, 13] }, { op := GateOp.and, inputs := [20, 21] }, { op := GateOp.or, inputs := [24, 26] }, { op := GateOp.and, inputs := [19, 25] }, { op := GateOp.or, inputs := [27, 28] }, { op := GateOp.and, inputs := [22, 23] }, { op := GateOp.or, inputs := [29, 30] }],
    output := 31 }

end PEqualNP.Outside.L_meta_62024

theorem PEqualNP.Outside.L_meta_62024 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27574745252 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_62024.W, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_62024.W, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
