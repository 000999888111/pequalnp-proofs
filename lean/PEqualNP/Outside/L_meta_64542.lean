import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64542

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [19, 12]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [15, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18292899 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64542

theorem PEqualNP.Outside.L_meta_64542 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18292899 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64542.witness, PEqualNP.Outside.L_meta_64542.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64542.witness_represents⟩
