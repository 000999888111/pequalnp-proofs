import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67460 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51539269911 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [7, 11]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.or, [2, 15]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [18, 19]⟩,
    ⟨.or, [11, 20]⟩,
    ⟨.and, [16, 23]⟩,
    ⟨.or, [0, 24]⟩,
    ⟨.or, [16, 22]⟩,
    ⟨.or, [17, 25]⟩,
    ⟨.or, [7, 21]⟩,
    ⟨.and, [24, 27]⟩,
    ⟨.and, [26, 29]⟩,
    ⟨.or, [13, 28]⟩,
    ⟨.and, [29, 31]⟩,
    ⟨.or, [30, 32]⟩,
    ⟨.or, [33, 34]⟩
  ], 35⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
