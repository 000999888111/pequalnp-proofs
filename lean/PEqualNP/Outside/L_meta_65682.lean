import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65682

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.or, [15, 8]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [18, 3]⟩, ⟨GateOp.and, [17, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362438 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65682

theorem PEqualNP.Outside.L_meta_65682 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362438 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65682.witness, PEqualNP.Outside.L_meta_65682.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65682.witness_represents⟩
