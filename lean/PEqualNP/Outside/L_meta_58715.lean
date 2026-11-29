import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58715 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270651198 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [8, 18]⟩], 19⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
