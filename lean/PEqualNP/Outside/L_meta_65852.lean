import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65852 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20420772 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [17, 14]⟩, ⟨.or, [0, 18]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [21, 16]⟩, ⟨.or, [22, 15]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
