import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66944 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60960481413 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [5, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [16, 10]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [18, 17]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [20, 6]⟩, ⟨.or, [23, 4]⟩, ⟨.or, [24, 2]⟩, ⟨.or, [25, 6]⟩, ⟨.and, [26, 19]⟩, ⟨.or, [22, 27]⟩, ⟨.or, [28, 21]⟩], 29⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
