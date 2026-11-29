import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66562 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50477962384 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [5, 10]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [8, 16]⟩,
    ⟨.or, [11, 17]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [18, 19]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [7, 19]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [20, 23]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [24, 25]⟩,
    ⟨.or, [20, 26]⟩
  ], 27⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
