import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59098 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114870 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [9, 17]⟩, ⟨.or, [3, 16]⟩, ⟨.not, [18]⟩, ⟨.and, [19, 20]⟩], 21⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
