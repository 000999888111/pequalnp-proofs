import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65202

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [19, 16]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444835 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65202

theorem PEqualNP.Outside.L_meta_65202 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444835 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65202.witness, PEqualNP.Outside.L_meta_65202.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65202.witness_represents⟩
