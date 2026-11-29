import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64556

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.and, [4, 11]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [21, 17]⟩, ⟨GateOp.or, [0, 4]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18293955 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64556

theorem PEqualNP.Outside.L_meta_64556 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18293955 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64556.witness, PEqualNP.Outside.L_meta_64556.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64556.witness_represents⟩
