import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64554 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18293954 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 4]⟩,
    ⟨.and, [14, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [16, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [12, 13]⟩,
    ⟨.or, [19, 15]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 18]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · decide
  · decide
  · decide +kernel
