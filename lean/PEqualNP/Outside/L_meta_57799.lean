import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57799 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50345 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [14, 17]⟩
  ], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
