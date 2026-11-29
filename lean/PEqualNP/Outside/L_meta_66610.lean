import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66610 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32987347968 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [6, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [16, 5]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [18, 3]⟩, ⟨.and, [7, 18]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [21, 19]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [22, 26]⟩], 27⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
