import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74714 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26957423 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [1, 15]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide
  · decide +kernel
