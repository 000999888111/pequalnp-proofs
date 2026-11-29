import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67604 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39283717846 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [10, 17]⟩,
    ⟨.or, [9, 18]⟩,
    ⟨.or, [6, 19]⟩,
    ⟨.or, [8, 18]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [1, 20]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [13, 23]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [21, 22]⟩,
    ⟨.and, [12, 24]⟩,
    ⟨.or, [25, 28]⟩,
    ⟨.or, [27, 29]⟩,
    ⟨.and, [20, 26]⟩,
    ⟨.or, [30, 31]⟩
  ], 32⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
