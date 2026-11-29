import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62868

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787936 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62868

theorem PEqualNP.Outside.L_meta_62868 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787936 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62868.witness, PEqualNP.Outside.L_meta_62868.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62868.witness_represents⟩
