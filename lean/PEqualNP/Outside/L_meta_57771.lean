import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57771 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (34630287503 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.not, [16]⟩
  ], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
