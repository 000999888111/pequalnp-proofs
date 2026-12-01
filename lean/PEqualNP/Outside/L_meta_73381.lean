import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73381

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [12, 6]⟩, ⟨GateOp.and, [14, 7]⟩, ⟨GateOp.and, [15, 8]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [21, 19]⟩, ⟨GateOp.or, [22, 5]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624555 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73381

theorem PEqualNP.Outside.L_meta_73381 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624555 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73381.witness, PEqualNP.Outside.L_meta_73381.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73381.witness_represents⟩
