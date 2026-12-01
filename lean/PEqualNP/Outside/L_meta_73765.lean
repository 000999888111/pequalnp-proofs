import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73765

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.and, [9, 12]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25976297 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73765

theorem PEqualNP.Outside.L_meta_73765 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 15 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25976297 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73765.witness, PEqualNP.Outside.L_meta_73765.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73765.witness_represents⟩
