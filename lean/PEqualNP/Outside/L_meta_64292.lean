import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64292

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.and, [12, 4]⟩, ⟨GateOp.or, [13, 20]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161893 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64292

theorem PEqualNP.Outside.L_meta_64292 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161893 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64292.witness, PEqualNP.Outside.L_meta_64292.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64292.witness_represents⟩
