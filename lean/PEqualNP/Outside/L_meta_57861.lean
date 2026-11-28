import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57861 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147758 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 8]⟩,
    ⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 7]⟩,
    ⟨.or, [3, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
