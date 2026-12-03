import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133938

open PEqualNP.CircuitLowerBounds

-- Circuit transferred from lean/PEqualNP/Outside/L_meta_72619.lean
-- at 192ae4d65a908efa05d8323729dfe63cfeb3991c.
-- We check its fan-in and the tighter size bound directly.
private def witness : Circuit :=
  ⟨[⟨.or, [0, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [5, 16]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [12, 18]⟩,
    ⟨.or, [17, 19]⟩], 20⟩

private theorem witness_fanIn : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_133938

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_133938 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495845 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133938.witness,
    PEqualNP.Outside.L_meta_133938.witness_fanIn, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
