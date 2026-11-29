import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61916 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5344354 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
