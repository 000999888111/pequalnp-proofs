import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75021 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808033 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [12, 8]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [14, 5]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [17, 15]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
