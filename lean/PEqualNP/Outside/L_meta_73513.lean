import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73513

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.and, [3, 15]⟩, ⟨GateOp.and, [4, 16]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [21, 19]⟩, ⟨GateOp.or, [22, 20]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24724975 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73513

theorem PEqualNP.Outside.L_meta_73513 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24724975 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73513.witness, PEqualNP.Outside.L_meta_73513.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73513.witness_represents⟩
