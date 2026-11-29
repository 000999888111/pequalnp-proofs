import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65796 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395429 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [19, 14]⟩, ⟨.and, [18, 13]⟩, ⟨.or, [20, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
