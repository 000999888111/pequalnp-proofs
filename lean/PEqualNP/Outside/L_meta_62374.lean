import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62374

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.or, [18, 11]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8590435 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62374

theorem PEqualNP.Outside.L_meta_62374 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8590435 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62374.witness, PEqualNP.Outside.L_meta_62374.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62374.witness_represents⟩
