import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64262

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.or, [2, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160801 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64262

theorem PEqualNP.Outside.L_meta_64262 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160801 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64262.witness, PEqualNP.Outside.L_meta_64262.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64262.witness_represents⟩
