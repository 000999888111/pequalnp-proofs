import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64294

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.and, [15, 7]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.or, [16, 11]⟩, ⟨GateOp.and, [18, 20]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161894 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64294

theorem PEqualNP.Outside.L_meta_64294 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161894 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64294.witness, PEqualNP.Outside.L_meta_64294.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64294.witness_represents⟩
