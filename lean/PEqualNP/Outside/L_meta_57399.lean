import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57399 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215353 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 6]⟩,
    ⟨.or, [0, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [12]⟩,
    ⟨.or, [1, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
