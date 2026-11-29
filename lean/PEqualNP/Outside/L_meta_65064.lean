import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65064 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397479 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [16, 5]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [19, 2]⟩, ⟨.or, [20, 17]⟩, ⟨.and, [18, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
