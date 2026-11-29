import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64938 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332870 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [19, 17]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
