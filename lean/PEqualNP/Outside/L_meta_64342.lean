import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64342 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193473 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 7]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [17, 14]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [18, 6]⟩, ⟨.or, [4, 20]⟩, ⟨.and, [19, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
