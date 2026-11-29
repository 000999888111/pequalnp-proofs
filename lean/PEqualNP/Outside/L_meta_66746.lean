import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66746 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40605648402 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [18, 20]⟩, ⟨.and, [21, 19]⟩, ⟨.and, [10, 16]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [24, 25]⟩], 26⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
