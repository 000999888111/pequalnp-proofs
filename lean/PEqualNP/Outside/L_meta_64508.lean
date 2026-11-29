import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64508

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [6, 18]⟩, ⟨GateOp.and, [18, 7]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.and, [21, 17]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291777 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64508

theorem PEqualNP.Outside.L_meta_64508 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291777 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64508.witness, PEqualNP.Outside.L_meta_64508.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64508.witness_represents⟩
