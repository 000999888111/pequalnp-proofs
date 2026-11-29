import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58615 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376759 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [3, 13]⟩, ⟨.not, [16]⟩, ⟨.and, [14, 17]⟩, ⟨.and, [15, 18]⟩], 19⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
