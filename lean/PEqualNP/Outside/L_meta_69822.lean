import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69822 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7574624 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [1, 10]⟩,
    ⟨.or, [5, 7]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [17, 16]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
