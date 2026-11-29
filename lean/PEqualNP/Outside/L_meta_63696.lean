import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63696 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16224355 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [16, 14]⟩, ⟨.or, [18, 17]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
