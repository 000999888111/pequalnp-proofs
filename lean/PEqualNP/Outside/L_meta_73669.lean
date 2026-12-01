import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73669

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [16, 11]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [23, 22]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25873967 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73669

theorem PEqualNP.Outside.L_meta_73669 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25873967 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73669.witness, PEqualNP.Outside.L_meta_73669.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73669.witness_represents⟩
