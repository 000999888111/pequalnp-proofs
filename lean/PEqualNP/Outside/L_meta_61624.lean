import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61624

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.or, [5, 14]⟩], 15⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247201 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_61624

theorem PEqualNP.Outside.L_meta_61624 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247201 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61624.witness, PEqualNP.Outside.L_meta_61624.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_61624.witness_represents⟩
