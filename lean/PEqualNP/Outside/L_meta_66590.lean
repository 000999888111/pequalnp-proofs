import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66590 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6302292373 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.and, [1, 8]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [5, 17]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.and, [22, 23]⟩,
    ⟨.or, [10, 17]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [15, 27]⟩,
    ⟨.or, [24, 25]⟩,
    ⟨.and, [26, 28]⟩,
    ⟨.or, [29, 30]⟩
  ], 31⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
