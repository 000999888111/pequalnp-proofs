import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63640 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16097511 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [15, 3]⟩, ⟨.and, [17, 13]⟩, ⟨.or, [18, 12]⟩, ⟨.or, [19, 16]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
