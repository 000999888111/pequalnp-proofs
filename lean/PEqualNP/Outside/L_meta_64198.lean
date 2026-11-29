import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64198

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [17, 11]⟩, ⟨GateOp.or, [18, 16]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18128099 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64198

theorem PEqualNP.Outside.L_meta_64198 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18128099 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64198.witness, PEqualNP.Outside.L_meta_64198.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64198.witness_represents⟩
