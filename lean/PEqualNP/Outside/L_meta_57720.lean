import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57720 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274894526 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.and, [15, 7]⟩,
    ⟨.or, [16, 11]⟩
  ], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
