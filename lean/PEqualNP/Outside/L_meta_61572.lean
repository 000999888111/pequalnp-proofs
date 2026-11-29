import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61572

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.and, [5, 12]⟩], 13⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 1082401 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_61572

theorem PEqualNP.Outside.L_meta_61572 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 1082401 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61572.witness, PEqualNP.Outside.L_meta_61572.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_61572.witness_represents⟩
