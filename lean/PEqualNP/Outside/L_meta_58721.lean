import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58721 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682542 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [3, 8]⟩,
    ⟨.and, [0, 10]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [13, 14]⟩,
    ⟨.not, [15]⟩, ⟨.or, [11, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
