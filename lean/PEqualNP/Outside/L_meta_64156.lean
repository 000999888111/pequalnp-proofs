import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64156

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.and, [12, 17]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.and, [16, 10]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18126979 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64156

theorem PEqualNP.Outside.L_meta_64156 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18126979 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64156.witness, PEqualNP.Outside.L_meta_64156.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64156.witness_represents⟩
