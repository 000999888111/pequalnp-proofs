import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63232 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12987619 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [17, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
