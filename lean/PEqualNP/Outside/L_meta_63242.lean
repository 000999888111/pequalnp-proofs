import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63242 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999136 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [16, 13]⟩, ⟨.and, [5, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
