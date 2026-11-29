import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76170

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [18, 13]⟩, ⟨GateOp.or, [21, 10]⟩, ⟨GateOp.and, [19, 20]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [20, 14]⟩, ⟨GateOp.or, [25, 1]⟩, ⟨GateOp.or, [23, 2]⟩, ⟨GateOp.and, [26, 22]⟩, ⟨GateOp.and, [27, 24]⟩, ⟨GateOp.or, [28, 29]⟩], 30⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  decide +kernel

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55974713118 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_76170

theorem PEqualNP.Outside.L_meta_76170 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55974713118 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76170.witness, PEqualNP.Outside.L_meta_76170.witness_gates, PEqualNP.Outside.L_meta_76170.witness_reads, by decide, PEqualNP.Outside.L_meta_76170.witness_represents⟩
