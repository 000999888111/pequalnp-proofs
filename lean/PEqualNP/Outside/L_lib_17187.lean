import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17187 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5174618170414041088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [14]⟩, ⟨.and, [16, 15]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
