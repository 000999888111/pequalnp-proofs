import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63978

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [16, 12]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [13, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17149159 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63978

theorem PEqualNP.Outside.L_meta_63978 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17149159 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63978.witness, PEqualNP.Outside.L_meta_63978.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63978.witness_represents⟩
