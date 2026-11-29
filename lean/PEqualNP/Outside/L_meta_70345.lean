import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70345

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [2, 6]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.and, [5, 15]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15861793 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70345

theorem PEqualNP.Outside.L_meta_70345 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15861793 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70345.witness, PEqualNP.Outside.L_meta_70345.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_70345.witness_represents⟩
