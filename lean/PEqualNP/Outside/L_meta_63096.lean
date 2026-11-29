import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63096 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803877 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [15, 3]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
