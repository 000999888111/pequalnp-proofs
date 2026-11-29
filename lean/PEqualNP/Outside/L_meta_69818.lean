import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69818

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [14, 7]⟩, ⟨GateOp.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_69818

theorem PEqualNP.Outside.L_meta_69818 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7573600 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69818.wit, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69818.wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel
  · decide +kernel
  · decide +kernel
