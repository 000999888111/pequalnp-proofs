import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68306 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56014482141 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 9]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [13, 6]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [16, 11]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [0, 19]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [2, 20]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [5, 17]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [27, 28]⟩, ⟨.or, [30, 29]⟩], 31⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
