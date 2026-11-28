import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57728 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277008059 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [12, 16]⟩
  ], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
