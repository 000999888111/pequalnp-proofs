import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62898 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788067 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 2]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [17, 12]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [16, 18]⟩, ⟨.and, [20, 19]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
