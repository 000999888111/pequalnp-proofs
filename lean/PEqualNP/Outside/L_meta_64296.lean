import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64296 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161895 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [19, 16]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
