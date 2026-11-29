import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61784 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 2163745 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [13, 12]⟩], 14⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide
