import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65588 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20360420 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [17, 14]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [19, 9]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [20, 16]⟩, ⟨.and, [11, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
