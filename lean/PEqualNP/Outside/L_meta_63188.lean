import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63188 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950688 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 8]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [18, 14]⟩, ⟨.or, [17, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
