import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64298

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.and, [12, 18]⟩, ⟨GateOp.or, [19, 17]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161927 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64298

theorem PEqualNP.Outside.L_meta_64298 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161927 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64298.witness, PEqualNP.Outside.L_meta_64298.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64298.witness_represents⟩
