import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_69775 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7441504 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [12, 13]⟩], 14⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
