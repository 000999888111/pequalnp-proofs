import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67614 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39749828700 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [8, 11]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [6, 17]⟩,
    ⟨.and, [16, 19]⟩,
    ⟨.or, [0, 20]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.or, [18, 22]⟩,
    ⟨.and, [15, 17]⟩,
    ⟨.and, [21, 23]⟩,
    ⟨.or, [24, 25]⟩
  ], 26⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
