import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57895 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164641 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
