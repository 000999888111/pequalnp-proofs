import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64746

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.and, [5, 11]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.and, [17, 3]⟩, ⟨GateOp.or, [13, 18]⟩, ⟨GateOp.and, [16, 22]⟩, ⟨GateOp.and, [12, 21]⟩, ⟨GateOp.or, [20, 23]⟩], 25⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324675 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64746

theorem PEqualNP.Outside.L_meta_64746 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324675 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64746.witness, PEqualNP.Outside.L_meta_64746.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64746.witness_represents⟩
