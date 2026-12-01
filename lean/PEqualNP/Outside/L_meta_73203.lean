import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73203

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [22, 19]⟩, ⟨GateOp.or, [23, 20]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620328 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73203

theorem PEqualNP.Outside.L_meta_73203 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620328 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73203.witness, PEqualNP.Outside.L_meta_73203.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73203.witness_represents⟩
