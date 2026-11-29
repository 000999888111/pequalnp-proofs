import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63994

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [21, 11]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17214695 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63994

theorem PEqualNP.Outside.L_meta_63994 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17214695 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63994.witness, PEqualNP.Outside.L_meta_63994.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63994.witness_represents⟩
