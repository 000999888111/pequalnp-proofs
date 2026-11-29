import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74734

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [19, 11]⟩, ⟨GateOp.or, [20, 15]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  decide +kernel

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983651 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_74734

theorem PEqualNP.Outside.L_meta_74734 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983651 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74734.witness, PEqualNP.Outside.L_meta_74734.witness_gates, PEqualNP.Outside.L_meta_74734.witness_reads, by decide, PEqualNP.Outside.L_meta_74734.witness_represents⟩
