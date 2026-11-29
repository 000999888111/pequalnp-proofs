import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63932 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17114339 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [13, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [17, 16]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 14]⟩, ⟨.or, [21, 15]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
