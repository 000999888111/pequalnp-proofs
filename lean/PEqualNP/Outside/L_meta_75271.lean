import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75271

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [0, 17]⟩, ⟨GateOp.and, [9, 18]⟩, ⟨GateOp.or, [13, 19]⟩, ⟨GateOp.not, [20]⟩, ⟨GateOp.or, [4, 21]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [22, 23]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275043 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75271

theorem PEqualNP.Outside.L_meta_75271 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275043 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75271.witness, PEqualNP.Outside.L_meta_75271.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_75271.witness_represents⟩
