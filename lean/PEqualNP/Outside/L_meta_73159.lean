import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73159

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.and, [6, 16]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [19, 15]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.or, [21, 18]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620197 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73159

theorem PEqualNP.Outside.L_meta_73159 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 13 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620197 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73159.witness, PEqualNP.Outside.L_meta_73159.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73159.witness_represents⟩
