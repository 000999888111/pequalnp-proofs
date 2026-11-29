import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64312

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [15, 8]⟩, ⟨GateOp.and, [12, 9]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.and, [17, 14]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [11, 4]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162917 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64312

theorem PEqualNP.Outside.L_meta_64312 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162917 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64312.witness, PEqualNP.Outside.L_meta_64312.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64312.witness_represents⟩
