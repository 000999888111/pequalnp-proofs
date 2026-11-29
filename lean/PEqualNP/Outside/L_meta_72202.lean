import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72202 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22657451 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.and, [1, 6]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.not, [17]⟩,
    ⟨.or, [14, 19]⟩,
    ⟨.or, [13, 20]⟩,
    ⟨.and, [18, 19]⟩,
    ⟨.or, [15, 22]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [23]⟩,
    ⟨.or, [21, 24]⟩,
    ⟨.and, [25, 26]⟩
  ], 27⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
