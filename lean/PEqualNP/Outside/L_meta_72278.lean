import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72278 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658499 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [5, 15]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.not, [19]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [9, 23]⟩,
    ⟨.and, [18, 24]⟩,
    ⟨.or, [11, 22]⟩,
    ⟨.or, [25, 26]⟩
  ], 27⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
