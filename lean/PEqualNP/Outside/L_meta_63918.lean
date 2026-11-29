import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63918

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.and, [15, 11]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17081571 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63918

theorem PEqualNP.Outside.L_meta_63918 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17081571 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63918.witness, PEqualNP.Outside.L_meta_63918.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63918.witness_represents⟩
