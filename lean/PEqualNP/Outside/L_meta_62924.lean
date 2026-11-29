import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62924 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790114 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 8]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [14, 5]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [16, 7]⟩, ⟨.and, [18, 10]⟩, ⟨.or, [19, 17]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
