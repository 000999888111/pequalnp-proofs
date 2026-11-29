import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75927 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48532303982 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 8]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [4, 16]⟩, ⟨.and, [3, 17]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [20, 15]⟩, ⟨.and, [20, 14]⟩, ⟨.or, [18, 22]⟩, ⟨.and, [21, 13]⟩, ⟨.or, [23, 19]⟩, ⟨.or, [25, 24]⟩], 26⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
