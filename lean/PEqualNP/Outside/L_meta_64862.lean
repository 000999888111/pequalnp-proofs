import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64862 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331747 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [5, 18]⟩, ⟨.and, [19, 13]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [20, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
