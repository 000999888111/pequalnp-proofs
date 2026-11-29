import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74809

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [2, 18]⟩, ⟨GateOp.and, [16, 19]⟩, ⟨GateOp.not, [20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26985967 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74809

theorem PEqualNP.Outside.L_meta_74809 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26985967 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74809.witness, PEqualNP.Outside.L_meta_74809.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_74809.witness_represents⟩
