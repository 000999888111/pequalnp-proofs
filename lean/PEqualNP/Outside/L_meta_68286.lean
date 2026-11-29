import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68286 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46342262184 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [2, 18]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [16, 19]⟩,
    ⟨.or, [9, 20]⟩,
    ⟨.and, [21, 23]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [12, 17]⟩,
    ⟨.and, [22, 25]⟩,
    ⟨.or, [19, 23]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [24, 26]⟩,
    ⟨.or, [27, 29]⟩,
    ⟨.and, [28, 31]⟩,
    ⟨.or, [30, 32]⟩
  ], 33⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
