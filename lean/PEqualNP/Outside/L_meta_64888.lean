import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64888 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331910 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [16, 18]⟩, ⟨.and, [17, 15]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
