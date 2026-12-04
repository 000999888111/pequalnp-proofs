import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16998 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8589343299544021552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [16, 15]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
