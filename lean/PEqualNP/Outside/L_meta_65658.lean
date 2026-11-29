import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65658

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [13, 18]⟩, ⟨GateOp.and, [17, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362369 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65658

theorem PEqualNP.Outside.L_meta_65658 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362369 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65658.witness, PEqualNP.Outside.L_meta_65658.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65658.witness_represents⟩
