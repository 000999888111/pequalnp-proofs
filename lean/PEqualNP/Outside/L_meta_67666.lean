import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67666 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46912350577 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 5]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [11, 18]⟩, ⟨.and, [7, 16]⟩, ⟨.or, [15, 6]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [23, 4]⟩, ⟨.and, [20, 24]⟩, ⟨.or, [22, 4]⟩, ⟨.and, [26, 19]⟩, ⟨.and, [16, 9]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [28, 25]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [29, 31]⟩], 33⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
