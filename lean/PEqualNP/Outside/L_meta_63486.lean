import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63486 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16029729 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [17, 14]⟩, ⟨.or, [16, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
