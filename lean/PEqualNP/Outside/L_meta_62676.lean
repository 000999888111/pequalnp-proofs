import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62676 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673824 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [13, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [4, 15]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [17, 16]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
