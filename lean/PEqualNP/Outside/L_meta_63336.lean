import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63336 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15862817 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 8]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 2]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [16, 7]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [17, 15]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
