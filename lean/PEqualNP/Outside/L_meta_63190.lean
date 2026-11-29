import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63190

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.and, [1, 15]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950689 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63190

theorem PEqualNP.Outside.L_meta_63190 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950689 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63190.witness, PEqualNP.Outside.L_meta_63190.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63190.witness_represents⟩
