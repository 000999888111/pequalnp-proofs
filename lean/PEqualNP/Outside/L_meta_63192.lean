import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63192

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.and, [12, 18]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.and, [20, 17]⟩, ⟨GateOp.or, [20, 16]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950690 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63192

theorem PEqualNP.Outside.L_meta_63192 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950690 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63192.witness, PEqualNP.Outside.L_meta_63192.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63192.witness_represents⟩
