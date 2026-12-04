import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17253 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13536061122905950408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [1, 11]⟩, ⟨.not, [11]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [10, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
