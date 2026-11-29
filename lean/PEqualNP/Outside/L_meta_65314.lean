import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65314

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [15, 2]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [19, 14]⟩, ⟨GateOp.or, [20, 15]⟩, ⟨GateOp.or, [18, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447269 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65314

theorem PEqualNP.Outside.L_meta_65314 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447269 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65314.witness, PEqualNP.Outside.L_meta_65314.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65314.witness_represents⟩
