import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58560 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215225 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [9, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [17, 18]⟩], 19⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
