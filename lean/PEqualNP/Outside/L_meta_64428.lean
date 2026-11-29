import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64428 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229511 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [17, 16]⟩, ⟨.and, [15, 10]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
