import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73275

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [11, 17]⟩, ⟨GateOp.or, [13, 18]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24622433 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73275

theorem PEqualNP.Outside.L_meta_73275 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 13 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24622433 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73275.witness, PEqualNP.Outside.L_meta_73275.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73275.witness_represents⟩
