import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58158 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442296 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [14, 17]⟩
  ], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
