import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64370

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.and, [5, 16]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.and, [19, 3]⟩, ⟨GateOp.or, [21, 20]⟩, ⟨GateOp.or, [22, 17]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193601 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64370

theorem PEqualNP.Outside.L_meta_64370 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193601 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64370.witness, PEqualNP.Outside.L_meta_64370.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64370.witness_represents⟩
