import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64990 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366823 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [9, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [13, 0]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [15, 4]⟩, ⟨.and, [17, 10]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [20, 14]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
