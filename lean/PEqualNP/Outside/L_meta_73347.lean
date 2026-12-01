import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73347

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 65536 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624484 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_73347

theorem PEqualNP.Outside.L_meta_73347 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624484 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73347.witness, PEqualNP.Outside.L_meta_73347.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73347.witness_represents⟩
