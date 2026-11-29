import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62880 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788000 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [17, 6]⟩, ⟨.or, [18, 14]⟩, ⟨.or, [19, 16]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
