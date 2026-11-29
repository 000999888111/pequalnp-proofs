import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70980 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67988166239 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [5, 10]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [6, 16]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [15, 18]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [17, 20]⟩,
    ⟨.or, [4, 22]⟩,
    ⟨.or, [20, 23]⟩,
    ⟨.and, [24, 25]⟩,
    ⟨.or, [21, 26]⟩,
    ⟨.or, [12, 27]⟩,
    ⟨.and, [0, 19]⟩,
    ⟨.or, [28, 29]⟩
  ], 30⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
