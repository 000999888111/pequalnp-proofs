import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64422 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229475 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 18]⟩, ⟨.and, [17, 4]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
