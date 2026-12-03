import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133658

open PEqualNP.CircuitLowerBounds

-- The circuit is from lean/PEqualNP/Outside/L_meta_71740.lean at
-- d31762d50cacd930113357148753b885ce17469e. Its gate list already has length ten.
private def witness : Circuit :=
  ⟨[⟨.or, [4, 7]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [17, 5]⟩,
    ⟨.or, [18, 16]⟩], 19⟩

private theorem witness_basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_133658

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_133658 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495523 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133658.witness,
    PEqualNP.Outside.L_meta_133658.witness_basis, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
