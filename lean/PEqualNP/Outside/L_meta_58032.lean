import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58032 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2213553 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [14, 17]⟩
  ], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
