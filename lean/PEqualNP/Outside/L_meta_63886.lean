import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63886

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.and, [3, 14]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079394 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63886

theorem PEqualNP.Outside.L_meta_63886 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079394 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63886.witness, PEqualNP.Outside.L_meta_63886.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63886.witness_represents⟩
