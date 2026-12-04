import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17039 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1089694423460237378 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [8, 14]⟩, ⟨.not, [12]⟩, ⟨.and, [16, 15]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
