import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65120 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398567 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [17, 13]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [19, 15]⟩, ⟨.or, [18, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
