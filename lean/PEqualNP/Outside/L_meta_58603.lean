import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58603 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6374832 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 18]⟩], 19⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
