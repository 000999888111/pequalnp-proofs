import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64274

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.and, [17, 12]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160865 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64274

theorem PEqualNP.Outside.L_meta_64274 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160865 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64274.witness, PEqualNP.Outside.L_meta_64274.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64274.witness_represents⟩
