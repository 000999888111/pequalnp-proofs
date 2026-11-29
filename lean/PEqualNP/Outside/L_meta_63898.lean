import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63898 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079491 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 6]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [17, 16]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [19, 15]⟩, ⟨.or, [18, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
