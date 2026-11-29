import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75354

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [3, 19]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541607 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75354

theorem PEqualNP.Outside.L_meta_75354 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541607 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75354.witness, PEqualNP.Outside.L_meta_75354.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_75354.witness_represents⟩
