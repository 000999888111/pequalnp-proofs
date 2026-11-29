import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61610

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [5, 11]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [13, 14]⟩], 15⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3246112 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_61610

theorem PEqualNP.Outside.L_meta_61610 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3246112 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61610.witness, PEqualNP.Outside.L_meta_61610.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_61610.witness_represents⟩
