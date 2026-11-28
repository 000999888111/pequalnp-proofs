import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58106 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4378169 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
