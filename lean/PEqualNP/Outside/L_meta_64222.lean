import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64222

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [18, 15]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18130114 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64222

theorem PEqualNP.Outside.L_meta_64222 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18130114 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64222.witness, PEqualNP.Outside.L_meta_64222.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64222.witness_represents⟩
