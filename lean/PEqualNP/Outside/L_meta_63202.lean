import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63202

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.or, [14, 6]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.or, [7, 16]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.and, [17, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950752 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63202

theorem PEqualNP.Outside.L_meta_63202 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950752 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63202.witness, PEqualNP.Outside.L_meta_63202.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63202.witness_represents⟩
