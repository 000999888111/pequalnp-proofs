import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16789 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8642539558180809964 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [11]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
