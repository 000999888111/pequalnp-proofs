import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63790

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [15, 8]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [18, 17]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235651 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63790

theorem PEqualNP.Outside.L_meta_63790 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235651 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63790.witness, PEqualNP.Outside.L_meta_63790.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63790.witness_represents⟩
