import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80988

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [10, 18]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.or, [1, 19]⟩, ⟨GateOp.or, [20, 12]⟩, ⟨GateOp.and, [22, 23]⟩, ⟨GateOp.or, [24, 21]⟩], 25⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  decide +kernel

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 280572286 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_80988

theorem PEqualNP.Outside.L_meta_80988 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 280572286 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80988.witness, PEqualNP.Outside.L_meta_80988.witness_gates, PEqualNP.Outside.L_meta_80988.witness_reads, by decide, PEqualNP.Outside.L_meta_80988.witness_represents⟩
