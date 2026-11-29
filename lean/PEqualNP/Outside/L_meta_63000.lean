import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63000

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [6, 17]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.and, [2, 19]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768963 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63000

theorem PEqualNP.Outside.L_meta_63000 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768963 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63000.witness, PEqualNP.Outside.L_meta_63000.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63000.witness_represents⟩
