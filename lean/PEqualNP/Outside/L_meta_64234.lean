import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64234 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18130150 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [18, 15]⟩, ⟨.and, [17, 1]⟩, ⟨.or, [20, 19]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
