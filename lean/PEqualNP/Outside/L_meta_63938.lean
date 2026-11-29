import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63938 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17114375 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [17, 12]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
