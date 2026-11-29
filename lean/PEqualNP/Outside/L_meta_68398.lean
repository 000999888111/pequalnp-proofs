import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68398 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24161355183 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [0, 16]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [11, 18]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [2, 19]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [15, 23]⟩, ⟨.or, [20, 24]⟩, ⟨.or, [17, 25]⟩], 26⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
