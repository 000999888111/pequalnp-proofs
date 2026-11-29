import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75263

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [0, 15]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [4, 18]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [5, 21]⟩, ⟨GateOp.or, [20, 22]⟩, ⟨GateOp.or, [19, 23]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213999 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75263

theorem PEqualNP.Outside.L_meta_75263 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213999 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75263.witness, PEqualNP.Outside.L_meta_75263.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_75263.witness_represents⟩
