import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64548 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18292999 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [17, 16]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
