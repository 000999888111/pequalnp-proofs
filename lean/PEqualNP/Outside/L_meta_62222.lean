import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62222 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7506944 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [3, 4]⟩,
      ⟨.and, [5, 11]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [7, 12]⟩,
      ⟨.or, [13, 14]⟩, ⟨.or, [16, 15]⟩], 17⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide
  · rfl
  · decide
