import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73671

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [15, 9]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [23, 20]⟩, ⟨GateOp.or, [24, 21]⟩, ⟨GateOp.or, [25, 22]⟩], 26⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25873999 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73671

theorem PEqualNP.Outside.L_meta_73671 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25873999 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73671.witness, PEqualNP.Outside.L_meta_73671.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73671.witness_represents⟩
