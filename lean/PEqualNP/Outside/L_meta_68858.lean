import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68858 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33375265782 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [11, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [1, 17]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [21, 19]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [10, 24]⟩, ⟨.or, [24, 19]⟩, ⟨.and, [20, 18]⟩, ⟨.or, [4, 18]⟩, ⟨.or, [2, 25]⟩, ⟨.or, [8, 27]⟩, ⟨.or, [23, 29]⟩, ⟨.or, [15, 21]⟩, ⟨.or, [30, 31]⟩, ⟨.and, [26, 33]⟩], 34⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
