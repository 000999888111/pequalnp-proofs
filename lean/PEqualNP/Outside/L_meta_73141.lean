import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73141

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [1, 17]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [2, 19]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [21, 16]⟩, ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.or, [23, 20]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24619303 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73141

theorem PEqualNP.Outside.L_meta_73141 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 18 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24619303 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73141.witness, PEqualNP.Outside.L_meta_73141.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73141.witness_represents⟩
