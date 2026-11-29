import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64838 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18328805 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [16, 12]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [19, 15]⟩, ⟨.or, [18, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
