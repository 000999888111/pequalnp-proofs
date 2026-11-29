import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64418

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [11, 3]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.or, [16, 1]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.and, [13, 18]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.and, [20, 17]⟩, ⟨GateOp.or, [14, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229473 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64418

theorem PEqualNP.Outside.L_meta_64418 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229473 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64418.witness, PEqualNP.Outside.L_meta_64418.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64418.witness_represents⟩
