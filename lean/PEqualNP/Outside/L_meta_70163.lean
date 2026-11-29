import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70163 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767937 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [16, 7]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [19, 15]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
