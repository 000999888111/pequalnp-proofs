import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73283

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.and, [9, 15]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24622439 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73283

theorem PEqualNP.Outside.L_meta_73283 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 15 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24622439 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73283.witness, PEqualNP.Outside.L_meta_73283.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73283.witness_represents⟩
