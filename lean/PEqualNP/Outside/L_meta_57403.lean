import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57403 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215612 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [12, 16]⟩
  ], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
