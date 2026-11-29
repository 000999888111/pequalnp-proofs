import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62926

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.or, [20, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790115 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62926

theorem PEqualNP.Outside.L_meta_62926 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790115 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62926.witness, PEqualNP.Outside.L_meta_62926.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62926.witness_represents⟩
