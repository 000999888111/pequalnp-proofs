import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58041 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215222 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [11, 17]⟩
  ], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
