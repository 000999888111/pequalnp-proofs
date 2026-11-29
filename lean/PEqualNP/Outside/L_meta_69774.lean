import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69774

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.and, [16, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7441473 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_69774

theorem PEqualNP.Outside.L_meta_69774 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7441473 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69774.witness, PEqualNP.Outside.L_meta_69774.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_69774.witness_represents⟩
