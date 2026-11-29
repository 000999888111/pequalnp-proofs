import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70281 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950755 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [13, 4]⟩,
    ⟨.and, [7, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 16]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [18, 17]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
