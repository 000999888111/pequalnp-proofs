import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61618

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [2, 6]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [5, 14]⟩], 15⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247137 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_61618

theorem PEqualNP.Outside.L_meta_61618 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247137 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61618.witness, PEqualNP.Outside.L_meta_61618.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_61618.witness_represents⟩
