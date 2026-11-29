import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64590 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18295012 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [17, 14]⟩, ⟨.or, [19, 16]⟩, ⟨.and, [18, 1]⟩, ⟨.or, [21, 20]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
