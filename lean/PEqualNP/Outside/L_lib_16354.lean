import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16354 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757311504949641248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [1, 15]⟩, ⟨.and, [16, 11]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
