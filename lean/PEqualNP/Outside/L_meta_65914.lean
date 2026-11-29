import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65914 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20423907 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [5, 17]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [19, 16]⟩, ⟨.or, [20, 18]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
