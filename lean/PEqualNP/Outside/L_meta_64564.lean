import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64564

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.and, [9, 18]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [20, 17]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [15, 23]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18293987 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64564

theorem PEqualNP.Outside.L_meta_64564 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18293987 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64564.witness, PEqualNP.Outside.L_meta_64564.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64564.witness_represents⟩
