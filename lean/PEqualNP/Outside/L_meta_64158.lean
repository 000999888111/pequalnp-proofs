import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64158 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18127011 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [11, 17]⟩, ⟨.and, [18, 10]⟩, ⟨.and, [17, 15]⟩, ⟨.or, [20, 16]⟩, ⟨.or, [19, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
