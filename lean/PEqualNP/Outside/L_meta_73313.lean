import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73313

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [12, 6]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 5]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624419 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73313

theorem PEqualNP.Outside.L_meta_73313 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624419 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73313.witness, PEqualNP.Outside.L_meta_73313.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73313.witness_represents⟩
