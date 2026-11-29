import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65678

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.or, [19, 13]⟩, ⟨GateOp.and, [20, 18]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362436 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65678

theorem PEqualNP.Outside.L_meta_65678 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362436 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65678.witness, PEqualNP.Outside.L_meta_65678.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65678.witness_represents⟩
