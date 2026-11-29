import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62714

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9705635 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62714

theorem PEqualNP.Outside.L_meta_62714 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9705635 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62714.witness, PEqualNP.Outside.L_meta_62714.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62714.witness_represents⟩
