import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65078

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.or, [17, 9]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.and, [19, 18]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397639 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65078

theorem PEqualNP.Outside.L_meta_65078 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397639 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65078.witness, PEqualNP.Outside.L_meta_65078.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65078.witness_represents⟩
