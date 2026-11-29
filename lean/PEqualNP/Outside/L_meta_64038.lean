import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64038

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [15, 11]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [18, 17]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17284195 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64038

theorem PEqualNP.Outside.L_meta_64038 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17284195 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64038.witness, PEqualNP.Outside.L_meta_64038.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64038.witness_represents⟩
