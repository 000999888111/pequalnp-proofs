import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63002 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768964 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [16, 2]⟩, ⟨.or, [18, 4]⟩, ⟨.and, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
