import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62928

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.and, [19, 18]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790116 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62928

theorem PEqualNP.Outside.L_meta_62928 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790116 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62928.witness, PEqualNP.Outside.L_meta_62928.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62928.witness_represents⟩
