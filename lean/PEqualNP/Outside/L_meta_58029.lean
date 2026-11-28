import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58029 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198969 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [6, 16]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
