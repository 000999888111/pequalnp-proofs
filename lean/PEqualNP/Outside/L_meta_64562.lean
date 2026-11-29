import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64562

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.and, [14, 9]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [16, 10]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.and, [14, 21]⟩, ⟨GateOp.or, [22, 20]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18293986 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64562

theorem PEqualNP.Outside.L_meta_64562 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18293986 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64562.witness, PEqualNP.Outside.L_meta_64562.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64562.witness_represents⟩
