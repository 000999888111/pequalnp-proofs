import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63216

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [18, 4]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [16, 20]⟩, ⟨GateOp.or, [2, 14]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12951781 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63216

theorem PEqualNP.Outside.L_meta_63216 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12951781 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63216.witness, PEqualNP.Outside.L_meta_63216.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63216.witness_represents⟩
