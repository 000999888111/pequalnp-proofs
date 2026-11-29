import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58227 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270582958 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [12, 0]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [17, 13]⟩
  ], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
