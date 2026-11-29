import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75037

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [12, 6]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.or, [17, 15]⟩], 18⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  decide +kernel

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32810211 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_75037

theorem PEqualNP.Outside.L_meta_75037 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32810211 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75037.witness, PEqualNP.Outside.L_meta_75037.witness_gates, PEqualNP.Outside.L_meta_75037.witness_reads, by decide, PEqualNP.Outside.L_meta_75037.witness_represents⟩
