import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63046

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.or, [18, 16]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771040 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63046

theorem PEqualNP.Outside.L_meta_63046 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771040 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63046.witness, PEqualNP.Outside.L_meta_63046.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63046.witness_represents⟩
