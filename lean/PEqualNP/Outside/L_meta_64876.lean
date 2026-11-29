import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64876 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331846 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [16, 14]⟩, ⟨.or, [1, 18]⟩, ⟨.and, [19, 17]⟩, ⟨.or, [20, 15]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
