import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61730 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5377122 (5 * i.val + j.val)) C) := by

  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [3, 4]⟩,
      ⟨.and, [5, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [7, 13]⟩,
      ⟨.or, [14, 15]⟩, ⟨.or, [17, 16]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide
  · rfl
  · decide
