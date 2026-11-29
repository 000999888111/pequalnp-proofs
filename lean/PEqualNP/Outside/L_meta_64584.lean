import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64584

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [6, 8]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.and, [15, 19]⟩, ⟨GateOp.and, [18, 16]⟩, ⟨GateOp.or, [13, 20]⟩, ⟨GateOp.or, [22, 21]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18295009 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64584

theorem PEqualNP.Outside.L_meta_64584 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18295009 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64584.witness, PEqualNP.Outside.L_meta_64584.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64584.witness_represents⟩
