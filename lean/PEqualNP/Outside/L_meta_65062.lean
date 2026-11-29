import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65062 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397478 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [18, 13]⟩, ⟨.or, [20, 19]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
