import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73199

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [22, 19]⟩, ⟨GateOp.or, [23, 20]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620326 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73199

theorem PEqualNP.Outside.L_meta_73199 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620326 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73199.witness, PEqualNP.Outside.L_meta_73199.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73199.witness_represents⟩
