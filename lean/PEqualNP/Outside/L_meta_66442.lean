import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66442 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35966899671 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [2, 7]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [8, 18]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [6, 17]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.and, [13, 17]⟩,
    ⟨.and, [19, 22]⟩,
    ⟨.or, [16, 20]⟩,
    ⟨.and, [19, 23]⟩,
    ⟨.or, [24, 25]⟩,
    ⟨.or, [27, 28]⟩,
    ⟨.and, [17, 26]⟩,
    ⟨.or, [21, 30]⟩,
    ⟨.or, [15, 31]⟩,
    ⟨.or, [29, 32]⟩
  ], 33⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
