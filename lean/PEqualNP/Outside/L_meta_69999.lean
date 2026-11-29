import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69999 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672800 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.and, [1, 6]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [5, 18]⟩,
    ⟨.or, [17, 19]⟩
  ], 20⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
