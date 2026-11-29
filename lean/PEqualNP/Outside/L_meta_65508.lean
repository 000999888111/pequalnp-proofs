import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65508 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20356327 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [13, 3]⟩, ⟨.or, [15, 6]⟩, ⟨.and, [18, 16]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
