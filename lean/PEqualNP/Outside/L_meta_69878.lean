import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69878

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_69878

theorem PEqualNP.Outside.L_meta_69878 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8622179 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69878.wit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69878.wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel
