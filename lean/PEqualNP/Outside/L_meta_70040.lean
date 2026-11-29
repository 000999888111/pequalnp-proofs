import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70040 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706562 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 13]⟩, ⟨.not, [13]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [17, 14]⟩, ⟨.or, [18, 16]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide
