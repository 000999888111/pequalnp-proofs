import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76462

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.or, [19, 3]⟩, ⟨GateOp.or, [15, 8]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.and, [23, 18]⟩, ⟨GateOp.and, [22, 20]⟩, ⟨GateOp.or, [24, 25]⟩, ⟨GateOp.or, [26, 21]⟩], 27⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  decide +kernel

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29460761206 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_76462

theorem PEqualNP.Outside.L_meta_76462 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29460761206 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76462.witness, PEqualNP.Outside.L_meta_76462.witness_gates, PEqualNP.Outside.L_meta_76462.witness_reads, by decide, PEqualNP.Outside.L_meta_76462.witness_represents⟩
