import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16497 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12360992367011902463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [13, 11]⟩, ⟨.not, [14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [8, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
