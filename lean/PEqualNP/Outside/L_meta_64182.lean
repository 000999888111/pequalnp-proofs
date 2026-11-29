import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64182

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [12, 3]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.and, [10, 4]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [18, 14]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18128003 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64182

theorem PEqualNP.Outside.L_meta_64182 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18128003 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64182.witness, PEqualNP.Outside.L_meta_64182.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64182.witness_represents⟩
