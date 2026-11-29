import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62966 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767905 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [5, 0]⟩,
    ⟨.or, [2, 3]⟩, ⟨.and, [7, 15]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [18, 16]⟩,
    ⟨.or, [19, 17]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
