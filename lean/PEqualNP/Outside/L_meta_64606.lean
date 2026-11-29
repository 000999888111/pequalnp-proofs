import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64606

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.and, [17, 14]⟩, ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.and, [12, 6]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [20, 11]⟩, ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.or, [23, 19]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18296034 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64606

theorem PEqualNP.Outside.L_meta_64606 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18296034 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64606.witness, PEqualNP.Outside.L_meta_64606.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64606.witness_represents⟩
