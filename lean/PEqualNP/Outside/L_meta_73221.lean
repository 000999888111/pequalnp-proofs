import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73221 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22662629 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [1, 9]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [10, 17]⟩,
    ⟨.or, [3, 16]⟩,
    ⟨.and, [15, 19]⟩,
    ⟨.or, [18, 20]⟩,
    ⟨.or, [18, 21]⟩
  ], 22⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
