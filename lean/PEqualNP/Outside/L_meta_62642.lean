import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62642

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [10, 1]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.or, [19, 14]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672800 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62642

theorem PEqualNP.Outside.L_meta_62642 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672800 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62642.witness, PEqualNP.Outside.L_meta_62642.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62642.witness_represents⟩
