import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64486 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18289763 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [4, 9]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [16, 10]⟩, ⟨.or, [17, 13]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [19, 14]⟩, ⟨.and, [18, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
