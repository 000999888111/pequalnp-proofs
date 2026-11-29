import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66890 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28193722203 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [10, 4]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [16, 6]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [19, 3]⟩, ⟨.and, [9, 18]⟩, ⟨.or, [11, 20]⟩, ⟨.or, [10, 18]⟩, ⟨.and, [15, 22]⟩, ⟨.or, [7, 21]⟩, ⟨.or, [23, 22]⟩, ⟨.or, [25, 1]⟩, ⟨.or, [26, 9]⟩, ⟨.or, [27, 24]⟩, ⟨.and, [28, 29]⟩, ⟨.or, [30, 12]⟩, ⟨.or, [31, 17]⟩], 32⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
