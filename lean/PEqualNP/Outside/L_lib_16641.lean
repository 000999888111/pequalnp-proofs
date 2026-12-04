import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16641 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14898469494048493841 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 4]⟩, ⟨.not, [12]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [15, 14]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
