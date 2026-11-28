import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57479 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4361660 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [0, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
