import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64524 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291905 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [8, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [10, 0]⟩,
    ⟨.or, [1, 12]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [14, 13]⟩,
    ⟨.and, [19, 18]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
