import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58038 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2214969 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
