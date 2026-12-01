import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73585

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.and, [13, 5]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.and, [16, 7]⟩, ⟨GateOp.and, [12, 8]⟩, ⟨GateOp.and, [11, 9]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [22, 19]⟩, ⟨GateOp.or, [23, 20]⟩, ⟨GateOp.or, [24, 21]⟩], 25⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755661 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73585

theorem PEqualNP.Outside.L_meta_73585 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755661 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73585.witness, PEqualNP.Outside.L_meta_73585.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73585.witness_represents⟩
