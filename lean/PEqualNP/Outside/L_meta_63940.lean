import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63940 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17114407 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 7]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [16, 10]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 14]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
