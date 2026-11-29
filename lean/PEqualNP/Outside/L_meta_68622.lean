import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68622 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13429085176 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [4, 9]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [16, 14]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [17, 13]⟩, ⟨.and, [2, 20]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [24, 17]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [22, 1]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [25, 23]⟩, ⟨.or, [30, 19]⟩, ⟨.and, [28, 29]⟩, ⟨.or, [32, 31]⟩], 33⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
