import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65306

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.and, [11, 6]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.and, [5, 17]⟩, ⟨GateOp.and, [19, 15]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [18, 22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447245 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65306

theorem PEqualNP.Outside.L_meta_65306 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447245 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65306.witness, PEqualNP.Outside.L_meta_65306.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65306.witness_represents⟩
