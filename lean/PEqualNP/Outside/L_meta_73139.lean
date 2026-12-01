import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73139

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.and, [3, 14]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [22, 19]⟩, ⟨GateOp.or, [23, 20]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24619299 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73139

theorem PEqualNP.Outside.L_meta_73139 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24619299 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73139.witness, PEqualNP.Outside.L_meta_73139.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73139.witness_represents⟩
