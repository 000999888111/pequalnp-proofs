import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65194

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [15, 1]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [18, 12]⟩, ⟨GateOp.and, [11, 8]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.or, [21, 22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444007 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65194

theorem PEqualNP.Outside.L_meta_65194 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444007 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65194.witness, PEqualNP.Outside.L_meta_65194.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65194.witness_represents⟩
