import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66638 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48908082985 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 9]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [17, 14]⟩, ⟨.or, [19, 0]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [15, 1]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [24, 11]⟩, ⟨.or, [23, 20]⟩, ⟨.and, [25, 20]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [27, 28]⟩, ⟨.or, [29, 22]⟩, ⟨.and, [30, 26]⟩], 31⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
