import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62526 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9637953 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [17, 16]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
