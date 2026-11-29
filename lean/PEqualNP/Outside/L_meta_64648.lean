import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64648

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.or, [19, 16]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18299111 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64648

theorem PEqualNP.Outside.L_meta_64648 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18299111 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64648.witness, PEqualNP.Outside.L_meta_64648.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64648.witness_represents⟩
