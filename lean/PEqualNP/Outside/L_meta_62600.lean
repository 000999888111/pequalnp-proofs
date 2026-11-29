import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62600 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669698 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [15, 1]⟩, ⟨.or, [16, 0]⟩, ⟨.and, [17, 10]⟩, ⟨.or, [18, 14]⟩, ⟨.or, [19, 13]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
