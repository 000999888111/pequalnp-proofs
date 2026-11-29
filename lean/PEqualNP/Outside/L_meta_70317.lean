import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70317 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999330 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 3]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [17, 10]⟩, ⟨.not, [16]⟩, ⟨.and, [19, 18]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
