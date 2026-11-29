import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70222 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803845 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 7]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [16, 3]⟩, ⟨.or, [17, 15]⟩, ⟨.not, [18]⟩, ⟨.and, [17, 8]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
