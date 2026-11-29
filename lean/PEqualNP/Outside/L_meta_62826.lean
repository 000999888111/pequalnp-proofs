import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62826 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9740513 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [11, 16]⟩, ⟨.and, [15, 5]⟩, ⟨.or, [17, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
