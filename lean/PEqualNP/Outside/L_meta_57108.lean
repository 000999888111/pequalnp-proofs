import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57108 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182065 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [9]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
