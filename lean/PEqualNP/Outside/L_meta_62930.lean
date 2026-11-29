import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62930

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.and, [17, 6]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [20, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790117 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62930

theorem PEqualNP.Outside.L_meta_62930 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790117 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62930.witness, PEqualNP.Outside.L_meta_62930.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62930.witness_represents⟩
