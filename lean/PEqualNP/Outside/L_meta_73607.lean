import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73607

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.or, [19, 14]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24759791 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73607

theorem PEqualNP.Outside.L_meta_73607 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24759791 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73607.witness, PEqualNP.Outside.L_meta_73607.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73607.witness_represents⟩
