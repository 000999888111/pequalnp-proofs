import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66440 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57794331038 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [16, 20]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [14, 19]⟩,
    ⟨.or, [1, 23]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [17, 21]⟩,
    ⟨.or, [15, 19]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [22, 24]⟩,
    ⟨.or, [28, 29]⟩,
    ⟨.and, [27, 30]⟩,
    ⟨.and, [30, 31]⟩,
    ⟨.or, [26, 32]⟩,
    ⟨.or, [18, 25]⟩,
    ⟨.or, [33, 34]⟩
  ], 35⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
