import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56891 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165048 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [4, 5]⟩,
    ⟨.and, [0, 9]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [6, 12]⟩,
    ⟨.not, [8]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
