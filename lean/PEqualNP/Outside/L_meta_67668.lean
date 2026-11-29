import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67668

open PEqualNP.CircuitLowerBounds

-- The six products cover the target on inputs with one active row and column.
def witness : Circuit :=
  ⟨[⟨.or, [8, 9]⟩, ⟨.and, [0, 12]⟩,
    ⟨.or, [1, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [14, 15]⟩,
    ⟨.or, [2, 5]⟩, ⟨.and, [17, 10]⟩,
    ⟨.or, [3, 4]⟩, ⟨.or, [19, 5]⟩, ⟨.or, [6, 7]⟩,
    ⟨.or, [21, 11]⟩, ⟨.and, [20, 22]⟩,
    ⟨.or, [9, 10]⟩, ⟨.and, [4, 24]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [13, 16]⟩, ⟨.or, [18, 23]⟩, ⟨.or, [25, 26]⟩,
    ⟨.or, [27, 28]⟩, ⟨.or, [30, 29]⟩], 31⟩

-- Finite checks follow the pattern of lean/PEqualNP/Outside/L_meta_62024.lean
-- at 5b245c582092c294241e39c861ef3ea76d0ea9e8, with a new witness.
theorem witness_monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_67668

theorem PEqualNP.Outside.L_meta_67668 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55759952204 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67668.witness,
    PEqualNP.Outside.L_meta_67668.witness_monotone, ?_, by decide, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
