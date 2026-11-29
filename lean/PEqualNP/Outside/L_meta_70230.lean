import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70230 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836576 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 6]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [0]⟩, ⟨.or, [14, 5]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [18, 4]⟩, ⟨.and, [17, 15]⟩, ⟨.or, [20, 19]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
