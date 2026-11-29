import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63030

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.and, [10, 7]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.and, [18, 17]⟩, ⟨GateOp.or, [16, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770945 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63030

theorem PEqualNP.Outside.L_meta_63030 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770945 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63030.witness, PEqualNP.Outside.L_meta_63030.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63030.witness_represents⟩
