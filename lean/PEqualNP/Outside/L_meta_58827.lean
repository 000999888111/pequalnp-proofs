import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58827 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114842 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.not, [17]⟩,
    ⟨.or, [18, 8]⟩,
    ⟨.or, [19, 16]⟩
  ], 20⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
