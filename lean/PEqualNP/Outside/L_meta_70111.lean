import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70111 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787905 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.and, [1, 6]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [15, 18]⟩,
    ⟨.or, [17, 19]⟩
  ], 20⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
