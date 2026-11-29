import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75049

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.and, [12, 6]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.or, [15, 17]⟩], 18⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  decide +kernel

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873635 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_75049

theorem PEqualNP.Outside.L_meta_75049 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873635 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75049.witness, PEqualNP.Outside.L_meta_75049.witness_gates, PEqualNP.Outside.L_meta_75049.witness_reads, by decide, PEqualNP.Outside.L_meta_75049.witness_represents⟩
