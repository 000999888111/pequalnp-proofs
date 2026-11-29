import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62896 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788065 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [14, 12]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [15, 3]⟩, ⟨.or, [6, 17]⟩, ⟨.or, [18, 16]⟩, ⟨.and, [13, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
