import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63282 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999334 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [14, 1]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [16, 2]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [17, 19]⟩, ⟨.and, [20, 12]⟩, ⟨.or, [21, 5]⟩, ⟨.and, [22, 16]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
