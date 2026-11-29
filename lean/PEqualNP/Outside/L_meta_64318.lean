import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64318

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [19, 7]⟩, ⟨GateOp.and, [20, 10]⟩, ⟨GateOp.or, [18, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162951 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64318

theorem PEqualNP.Outside.L_meta_64318 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162951 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64318.witness, PEqualNP.Outside.L_meta_64318.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64318.witness_represents⟩
