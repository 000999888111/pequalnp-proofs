import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_133692 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563437 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [17]⟩, ⟨.and, [16, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide
