import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64484

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.and, [17, 14]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [19, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18289762 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64484

theorem PEqualNP.Outside.L_meta_64484 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18289762 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64484.witness, PEqualNP.Outside.L_meta_64484.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64484.witness_represents⟩
