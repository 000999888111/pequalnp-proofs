import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70439 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030850 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [17, 7]⟩, ⟨.or, [18, 13]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [21, 16]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
