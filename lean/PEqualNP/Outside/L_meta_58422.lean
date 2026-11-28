import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58422 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2117052 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [9, 9]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [14, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.and, [17, 15]⟩,
    ⟨.or, [18, 16]⟩
  ], 19⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
