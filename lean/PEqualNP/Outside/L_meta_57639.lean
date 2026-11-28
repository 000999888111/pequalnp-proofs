import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57639 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649529 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.not, [16]⟩
  ], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
