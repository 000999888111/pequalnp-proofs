import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65156

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.and, [8, 1]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [14, 18]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.and, [21, 19]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18399719 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65156

theorem PEqualNP.Outside.L_meta_65156 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18399719 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65156.witness, PEqualNP.Outside.L_meta_65156.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65156.witness_represents⟩
