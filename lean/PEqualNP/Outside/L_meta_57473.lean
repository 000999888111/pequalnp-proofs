import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57473 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4345533 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩
  ], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
