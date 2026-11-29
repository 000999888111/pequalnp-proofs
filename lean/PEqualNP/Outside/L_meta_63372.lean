import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63372

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [5, 12]⟩,
    ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.and, [12, 16]⟩,
    ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.and, [4, 14]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.and, [18, 20]⟩,
    ⟨GateOp.or, [19, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15930465 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63372

theorem PEqualNP.Outside.L_meta_63372 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15930465 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_63372.witness, PEqualNP.Outside.L_meta_63372.witness_gates, by decide, by decide,
    PEqualNP.Outside.L_meta_63372.witness_represents⟩
