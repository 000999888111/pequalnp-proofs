import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16398 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17721938279167920315 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [7]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
