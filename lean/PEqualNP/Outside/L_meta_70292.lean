import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70292

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.and, [16, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12987616 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70292

theorem PEqualNP.Outside.L_meta_70292 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12987616 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70292.witness, PEqualNP.Outside.L_meta_70292.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_70292.witness_represents⟩
