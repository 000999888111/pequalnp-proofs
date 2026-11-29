import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70314

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 1] }, { op := GateOp.and, inputs := [5, 10] }, { op := GateOp.and, inputs := [4, 6] }, { op := GateOp.and, inputs := [3, 7] }, { op := GateOp.or, inputs := [2, 10] }, { op := GateOp.and, inputs := [8, 14] }, { op := GateOp.or, inputs := [11, 12] }, { op := GateOp.or, inputs := [13, 16] }, { op := GateOp.or, inputs := [15, 17] }, { op := GateOp.or, inputs := [9, 18] }, { op := GateOp.not, inputs := [19] }],
    output := 20 }

end PEqualNP.Outside.L_meta_70314

theorem PEqualNP.Outside.L_meta_70314 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999302 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70314.wit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70314.wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel
