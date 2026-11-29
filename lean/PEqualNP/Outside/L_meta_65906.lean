import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65906 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20423877 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 0]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [18, 15]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [21, 17]⟩, ⟨.or, [19, 22]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [23, 24]⟩], 25⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
