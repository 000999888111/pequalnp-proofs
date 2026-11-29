import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67610 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47041606721 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.and, [3, 10]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.or, [1, 19]⟩,
    ⟨.and, [15, 20]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [5, 19]⟩,
    ⟨.and, [17, 23]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [7, 18]⟩,
    ⟨.and, [24, 26]⟩,
    ⟨.and, [24, 27]⟩,
    ⟨.or, [25, 28]⟩
  ], 29⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
