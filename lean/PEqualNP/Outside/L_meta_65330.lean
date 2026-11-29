import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65330 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19448289 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 3]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [18, 1]⟩, ⟨.or, [17, 13]⟩, ⟨.and, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
