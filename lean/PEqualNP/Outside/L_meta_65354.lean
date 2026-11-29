import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65354 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449313 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [13, 6]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [16, 10]⟩, ⟨.and, [17, 12]⟩, ⟨.or, [19, 18]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
