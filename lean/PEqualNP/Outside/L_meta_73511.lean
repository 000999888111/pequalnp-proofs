import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73511

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [15, 9]⟩, ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [19, 14]⟩, ⟨GateOp.or, [20, 16]⟩,
    ⟨GateOp.or, [21, 17]⟩, ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.not, [23]⟩], 24⟩

end PEqualNP.Outside.L_meta_73511

theorem PEqualNP.Outside.L_meta_73511 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24724971 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73511.wit, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73511.wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel
  · decide +kernel
  · decide +kernel
