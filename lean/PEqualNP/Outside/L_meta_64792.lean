import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64792

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.and, [12, 8]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [18, 13]⟩, ⟨GateOp.and, [19, 17]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326791 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64792

theorem PEqualNP.Outside.L_meta_64792 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326791 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64792.witness, PEqualNP.Outside.L_meta_64792.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64792.witness_represents⟩
