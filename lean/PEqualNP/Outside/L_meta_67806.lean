import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67806 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24013875417 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [6, 1]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [19, 18]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [3, 22]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [20, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [3, 16]⟩, ⟨.or, [21, 27]⟩, ⟨.and, [25, 26]⟩, ⟨.and, [12, 24]⟩, ⟨.and, [24, 29]⟩, ⟨.or, [2, 20]⟩, ⟨.or, [32, 30]⟩], 34⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
