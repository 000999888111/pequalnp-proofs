import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65088 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398306 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [17, 13]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [18, 15]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
