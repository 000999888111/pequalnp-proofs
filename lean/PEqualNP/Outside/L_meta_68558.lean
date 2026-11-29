import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68558 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1232380697 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.and, [2, 9]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [8, 17]⟩,
    ⟨.or, [1, 19]⟩,
    ⟨.and, [6, 19]⟩,
    ⟨.or, [18, 21]⟩,
    ⟨.or, [20, 23]⟩,
    ⟨.or, [9, 24]⟩,
    ⟨.and, [22, 26]⟩,
    ⟨.or, [25, 27]⟩
  ], 28⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
