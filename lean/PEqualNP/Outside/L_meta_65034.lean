import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65034

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.and, [9, 15]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18396519 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65034

theorem PEqualNP.Outside.L_meta_65034 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18396519 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65034.witness, PEqualNP.Outside.L_meta_65034.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65034.witness_represents⟩
