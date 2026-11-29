import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62724 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706562 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [18, 17]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
