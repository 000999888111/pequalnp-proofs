import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63214

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [0, 17]⟩, ⟨GateOp.and, [18, 16]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12951780 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63214

theorem PEqualNP.Outside.L_meta_63214 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12951780 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63214.witness, PEqualNP.Outside.L_meta_63214.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63214.witness_represents⟩
