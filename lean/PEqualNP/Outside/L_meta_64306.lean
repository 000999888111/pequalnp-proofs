import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64306 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162914 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [4, 9]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [17, 2]⟩, ⟨.or, [18, 6]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [20, 19]⟩, ⟨.or, [10, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
