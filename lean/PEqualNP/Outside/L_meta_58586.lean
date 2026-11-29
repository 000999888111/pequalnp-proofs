import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58586 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311736 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [0, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 1]⟩,
    ⟨.not, [3]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [8, 9]⟩,
    ⟨.and, [9, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [3, 6]⟩,
    ⟨.and, [4, 17]⟩, ⟨.or, [16, 18]⟩], 19⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
