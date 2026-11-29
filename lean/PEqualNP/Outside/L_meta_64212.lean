import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64212

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.or, [16, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18129122 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64212

theorem PEqualNP.Outside.L_meta_64212 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18129122 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64212.witness, PEqualNP.Outside.L_meta_64212.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64212.witness_represents⟩
