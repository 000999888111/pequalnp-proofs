import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65522 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358338 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 6]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [15, 7]⟩, ⟨.and, [15, 10]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [17, 3]⟩, ⟨.and, [19, 16]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [22, 21]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
