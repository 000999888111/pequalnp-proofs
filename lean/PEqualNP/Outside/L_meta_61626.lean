import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61626

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [6, 13]⟩], 14⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247203 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_61626

theorem PEqualNP.Outside.L_meta_61626 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247203 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61626.witness, PEqualNP.Outside.L_meta_61626.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_61626.witness_represents⟩
