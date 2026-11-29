import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74955

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 9]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [1, 18]⟩, ⟨GateOp.or, [5, 19]⟩, ⟨GateOp.and, [14, 20]⟩, ⟨GateOp.or, [0, 21]⟩, ⟨GateOp.or, [10, 20]⟩, ⟨GateOp.and, [13, 22]⟩, ⟨GateOp.and, [17, 23]⟩, ⟨GateOp.not, [25]⟩, ⟨GateOp.or, [24, 26]⟩], 27⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30306031 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74955

theorem PEqualNP.Outside.L_meta_74955 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30306031 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74955.witness, PEqualNP.Outside.L_meta_74955.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_74955.witness_represents⟩
