import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73449

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [15, 8]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [0, 16]⟩, ⟨GateOp.and, [2, 17]⟩, ⟨GateOp.and, [4, 18]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [23, 21]⟩, ⟨GateOp.or, [24, 22]⟩], 25⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690123 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73449

theorem PEqualNP.Outside.L_meta_73449 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690123 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73449.witness, PEqualNP.Outside.L_meta_73449.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73449.witness_represents⟩
