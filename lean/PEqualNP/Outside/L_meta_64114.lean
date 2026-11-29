import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64114

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [17, 9]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17317223 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64114

theorem PEqualNP.Outside.L_meta_64114 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17317223 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64114.witness, PEqualNP.Outside.L_meta_64114.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64114.witness_represents⟩
