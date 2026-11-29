import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65310

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [18, 16]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 13]⟩, ⟨GateOp.or, [20, 21]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447267 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65310

theorem PEqualNP.Outside.L_meta_65310 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447267 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65310.witness, PEqualNP.Outside.L_meta_65310.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65310.witness_represents⟩
