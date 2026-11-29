import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69907

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_69907

theorem PEqualNP.Outside.L_meta_69907 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8658019 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69907.wit, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69907.wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel
  · decide +kernel
  · decide +kernel
