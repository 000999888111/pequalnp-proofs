import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64572

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [12, 4]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [16, 11]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.or, [13, 19]⟩, ⟨GateOp.or, [17, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18294023 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64572

theorem PEqualNP.Outside.L_meta_64572 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18294023 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64572.witness, PEqualNP.Outside.L_meta_64572.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64572.witness_represents⟩
