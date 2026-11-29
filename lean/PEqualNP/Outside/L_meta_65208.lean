import Mathlib
import PEqualNP.Defs

-- Witness-checking pattern from lean/PEqualNP/Outside/L_meta_63108.lean
-- at 9663819463354937e33e01f1a798082b8e83855d; the circuit is new.
theorem PEqualNP.Outside.L_meta_65208 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444930 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [11, 8]⟩,
    ⟨.or, [7, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [0, 14]⟩,
    ⟨.and, [10, 15]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [3, 7]⟩,
    ⟨.or, [11, 9]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [17, 20]⟩,
    ⟨.or, [16, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
