import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72080

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [5, 6] }, { op := GateOp.and, inputs := [4, 10] }, { op := GateOp.or, inputs := [1, 3] }, { op := GateOp.and, inputs := [7, 12] }, { op := GateOp.or, inputs := [0, 3] }, { op := GateOp.or, inputs := [4, 14] }, { op := GateOp.and, inputs := [8, 15] }, { op := GateOp.or, inputs := [0, 1] }, { op := GateOp.or, inputs := [2, 17] }, { op := GateOp.and, inputs := [9, 18] }, { op := GateOp.or, inputs := [11, 13] }, { op := GateOp.or, inputs := [16, 20] }, { op := GateOp.or, inputs := [19, 21] }, { op := GateOp.not, inputs := [22] }],
    output := 23 }

end PEqualNP.Outside.L_meta_72080

theorem PEqualNP.Outside.L_meta_72080 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609831 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_72080.W, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_72080.W, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
