import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71826

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [0, 5] }, { op := GateOp.and, inputs := [3, 6] }, { op := GateOp.or, inputs := [7, 8] }, { op := GateOp.or, inputs := [3, 4] }, { op := GateOp.and, inputs := [12, 13] }, { op := GateOp.or, inputs := [0, 1] }, { op := GateOp.or, inputs := [2, 15] }, { op := GateOp.and, inputs := [9, 16] }, { op := GateOp.or, inputs := [10, 11] }, { op := GateOp.or, inputs := [14, 18] }, { op := GateOp.or, inputs := [17, 19] }, { op := GateOp.not, inputs := [20] }],
    output := 21 }

end PEqualNP.Outside.L_meta_71826

theorem PEqualNP.Outside.L_meta_71826 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495854 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_71826.W, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_71826.W, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
