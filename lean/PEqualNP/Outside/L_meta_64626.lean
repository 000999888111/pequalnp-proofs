import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64626

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.and, [17, 13]⟩, ⟨GateOp.and, [11, 16]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18298977 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64626

theorem PEqualNP.Outside.L_meta_64626 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18298977 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64626.witness, PEqualNP.Outside.L_meta_64626.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64626.witness_represents⟩
