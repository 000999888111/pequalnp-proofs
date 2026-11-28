import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58377 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17080 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [17, 18]⟩], 19⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
