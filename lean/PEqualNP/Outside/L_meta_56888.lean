import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56888 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164926 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [7, 16]⟩], 17⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
