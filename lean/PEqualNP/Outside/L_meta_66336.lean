import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66336 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53577870034 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 9]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [16, 2]⟩, ⟨.or, [17, 3]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [21, 12]⟩, ⟨.or, [21, 13]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [25, 23]⟩, ⟨.or, [24, 14]⟩, ⟨.and, [27, 20]⟩, ⟨.or, [26, 5]⟩, ⟨.or, [29, 28]⟩, ⟨.or, [19, 22]⟩, ⟨.and, [31, 30]⟩], 32⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
