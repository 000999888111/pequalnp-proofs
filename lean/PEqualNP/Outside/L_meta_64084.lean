import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64084

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.or, [18, 17]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17312999 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64084

theorem PEqualNP.Outside.L_meta_64084 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17312999 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64084.witness, PEqualNP.Outside.L_meta_64084.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64084.witness_represents⟩
