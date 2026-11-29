import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63050

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [14, 6]⟩, ⟨GateOp.and, [15, 4]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.and, [17, 6]⟩, ⟨GateOp.or, [13, 18]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.and, [14, 11]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771042 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63050

theorem PEqualNP.Outside.L_meta_63050 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771042 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63050.witness, PEqualNP.Outside.L_meta_63050.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63050.witness_represents⟩
