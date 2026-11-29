import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62648 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672803 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [16, 3]⟩, ⟨.and, [17, 15]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
