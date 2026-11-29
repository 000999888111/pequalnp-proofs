import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63892 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079459 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [9, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [15, 5]⟩, ⟨.and, [12, 7]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [18, 10]⟩, ⟨.or, [17, 16]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [21, 14]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
