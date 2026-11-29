import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65344 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449191 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [0, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [17, 14]⟩, ⟨.or, [16, 2]⟩, ⟨.and, [17, 14]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [21, 20]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
