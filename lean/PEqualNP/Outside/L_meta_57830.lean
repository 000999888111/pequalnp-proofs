import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57830 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114992 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.not, [4]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [11, 17]⟩
  ], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
