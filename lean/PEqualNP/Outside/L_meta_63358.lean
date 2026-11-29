import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63358

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.and, [16, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895648 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63358

theorem PEqualNP.Outside.L_meta_63358 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895648 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63358.witness, PEqualNP.Outside.L_meta_63358.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63358.witness_represents⟩
