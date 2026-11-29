import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64702 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323522 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [0, 16]⟩, ⟨.or, [9, 18]⟩, ⟨.and, [19, 10]⟩, ⟨.or, [20, 17]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
