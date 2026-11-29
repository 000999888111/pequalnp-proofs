import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64446 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18230503 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [4, 15]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [20, 19]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
