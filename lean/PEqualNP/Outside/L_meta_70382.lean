import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70382

open PEqualNP.CircuitLowerBounds

-- Recognize the missing entries: three isolated pairs, all of column 4,
-- and column 3 outside row 4. The final NOT takes their complement.
private def witness : Circuit :=
  ⟨[⟨.and, [0, 7]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 5]⟩,
    ⟨.or, [10, 11]⟩, ⟨.or, [13, 12]⟩,
    ⟨.not, [4]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [9, 16]⟩,
    ⟨.or, [14, 17]⟩, ⟨.not, [18]⟩], 19⟩

-- Gate-list case split adapted from lean/PEqualNP/Outside/L_meta_61572.lean
-- at a9f226a1f1b1f1cf643803436a848ccf2c4fbd60, for FanInTwo with NOT.
private theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70382

theorem PEqualNP.Outside.L_meta_70382 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15964323 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_70382.witness, PEqualNP.Outside.L_meta_70382.witness_gates,
    by decide, by decide, by decide⟩
