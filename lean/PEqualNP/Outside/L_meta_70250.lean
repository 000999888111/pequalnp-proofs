import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70250

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 1] }, { op := GateOp.or, inputs := [5, 6] }, { op := GateOp.or, inputs := [7, 11] }, { op := GateOp.and, inputs := [10, 12] }, { op := GateOp.and, inputs := [2, 8] }, { op := GateOp.or, inputs := [5, 8] }, { op := GateOp.and, inputs := [3, 15] }, { op := GateOp.or, inputs := [8, 11] }, { op := GateOp.and, inputs := [4, 17] }, { op := GateOp.or, inputs := [13, 14] }, { op := GateOp.or, inputs := [16, 19] }, { op := GateOp.or, inputs := [18, 20] }],
    output := 21 }

end PEqualNP.Outside.L_meta_70250

theorem PEqualNP.Outside.L_meta_70250 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11837671 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70250.wit, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70250.wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel
  · decide +kernel
  · decide +kernel
