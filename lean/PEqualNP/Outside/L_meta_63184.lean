import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63184

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950659 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63184

theorem PEqualNP.Outside.L_meta_63184 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950659 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63184.witness, PEqualNP.Outside.L_meta_63184.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63184.witness_represents⟩
