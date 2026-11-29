import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70236 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836608 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [17, 16]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [19, 18]⟩, ⟨.and, [20, 15]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
