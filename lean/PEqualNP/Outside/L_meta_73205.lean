import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73205

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.and, [11, 6]⟩, ⟨GateOp.and, [12, 7]⟩, ⟨GateOp.and, [14, 8]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [21, 5]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620329 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73205

theorem PEqualNP.Outside.L_meta_73205 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620329 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73205.witness, PEqualNP.Outside.L_meta_73205.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73205.witness_represents⟩
