import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70128 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788068 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [12, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [19, 15]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
