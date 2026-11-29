import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64416

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [15, 0]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.and, [17, 13]⟩, ⟨GateOp.or, [19, 18]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.or, [12, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229443 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64416

theorem PEqualNP.Outside.L_meta_64416 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229443 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64416.witness, PEqualNP.Outside.L_meta_64416.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64416.witness_represents⟩
