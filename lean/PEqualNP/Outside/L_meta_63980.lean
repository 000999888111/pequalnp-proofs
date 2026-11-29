import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63980

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [16, 17]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [20, 21]⟩], 22⟩

-- Gate-membership proof follows L_meta_61572.lean at 0ce9ee42a7f56ac4b15a55def0a56989d1923a9d.
private theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_63980

open PEqualNP.Outside.L_meta_63980 in
theorem PEqualNP.Outside.L_meta_63980 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17180967 (5 * i.val + j.val)) C :=
  ⟨witness, witness_gates, by decide +kernel, by decide +kernel, by decide +kernel⟩
