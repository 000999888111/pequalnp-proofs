import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65952 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20426979 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [17, 10]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [20, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
