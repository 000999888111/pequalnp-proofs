import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68610 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13009154740 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 9]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [15, 6]⟩, ⟨.and, [14, 18]⟩, ⟨.and, [4, 19]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [20, 2]⟩, ⟨.or, [23, 22]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [1, 26]⟩, ⟨.or, [25, 27]⟩], 28⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
