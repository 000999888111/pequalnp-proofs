import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63108 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836578 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [16, 1]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [18, 3]⟩, ⟨.and, [21, 20]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
