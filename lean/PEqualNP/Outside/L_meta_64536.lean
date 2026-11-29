import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64536

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [18, 10]⟩, ⟨GateOp.or, [19, 13]⟩, ⟨GateOp.or, [16, 8]⟩, ⟨GateOp.and, [21, 20]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291939 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64536

theorem PEqualNP.Outside.L_meta_64536 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291939 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64536.witness, PEqualNP.Outside.L_meta_64536.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64536.witness_represents⟩
