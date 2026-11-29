import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72499 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20493734 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [7, 8]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [2, 15]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [18, 20]⟩,
    ⟨.or, [19, 21]⟩
  ], 22⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
