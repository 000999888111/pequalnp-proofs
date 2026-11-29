import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73319 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776745 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [3, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [0, 18]⟩,
    ⟨.or, [8, 17]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [1, 19]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.or, [21, 23]⟩,
    ⟨.or, [20, 24]⟩,
    ⟨.or, [22, 24]⟩,
    ⟨.and, [25, 26]⟩
  ], 27⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
