import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64844

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.and, [19, 11]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [22, 15]⟩, ⟨GateOp.or, [21, 23]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18329926 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64844

theorem PEqualNP.Outside.L_meta_64844 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18329926 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64844.witness, PEqualNP.Outside.L_meta_64844.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64844.witness_represents⟩
