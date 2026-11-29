import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63054 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771044 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [5, 16]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [17, 4]⟩, ⟨.or, [19, 15]⟩, ⟨.or, [20, 18]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
