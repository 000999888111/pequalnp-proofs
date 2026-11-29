import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70417

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 8]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [12, 17]⟩, ⟨GateOp.or, [9, 18]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.or, [16, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16028768 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70417

theorem PEqualNP.Outside.L_meta_70417 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16028768 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70417.witness, PEqualNP.Outside.L_meta_70417.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_70417.witness_represents⟩
