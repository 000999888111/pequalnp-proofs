import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63262 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999267 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [17, 16]⟩, ⟨.or, [18, 5]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
