import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67336 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36638514300 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [0, 9]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [15, 6]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [17, 19]⟩, ⟨.and, [20, 18]⟩, ⟨.or, [19, 14]⟩, ⟨.or, [17, 7]⟩, ⟨.and, [5, 22]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [24, 26]⟩, ⟨.and, [5, 24]⟩, ⟨.or, [21, 28]⟩, ⟨.and, [8, 22]⟩, ⟨.or, [12, 30]⟩, ⟨.and, [7, 7]⟩, ⟨.or, [31, 32]⟩], 34⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
