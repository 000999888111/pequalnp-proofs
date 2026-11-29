import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64808

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [17, 1]⟩, ⟨GateOp.or, [18, 12]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.and, [15, 19]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327750 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64808

theorem PEqualNP.Outside.L_meta_64808 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327750 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64808.witness, PEqualNP.Outside.L_meta_64808.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64808.witness_represents⟩
