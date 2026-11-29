import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69412 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46152432436 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [1, 8]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [16, 19]⟩, ⟨.and, [20, 14]⟩, ⟨.or, [23, 22]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [21, 4]⟩, ⟨.and, [26, 17]⟩, ⟨.or, [24, 27]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [28, 11]⟩], 30⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
