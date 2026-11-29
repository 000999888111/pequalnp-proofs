import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72170

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [7, 16]⟩,
    ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_72170

theorem PEqualNP.Outside.L_meta_72170 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21646863 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_72170.wit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_72170.wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel
