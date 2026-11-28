import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58293 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270715832 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
