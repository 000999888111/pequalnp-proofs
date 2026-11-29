import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64380

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.and, [16, 3]⟩, ⟨GateOp.and, [15, 4]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.or, [12, 20]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193606 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64380

theorem PEqualNP.Outside.L_meta_64380 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193606 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64380.witness, PEqualNP.Outside.L_meta_64380.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64380.witness_represents⟩
