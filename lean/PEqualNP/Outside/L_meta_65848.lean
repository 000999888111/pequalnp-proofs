import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65848

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.and, [14, 10]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.and, [20, 16]⟩, ⟨GateOp.and, [3, 19]⟩, ⟨GateOp.or, [18, 22]⟩, ⟨GateOp.or, [23, 21]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20420769 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65848

theorem PEqualNP.Outside.L_meta_65848 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20420769 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65848.witness, PEqualNP.Outside.L_meta_65848.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65848.witness_represents⟩
