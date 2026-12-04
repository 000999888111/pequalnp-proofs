import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16607 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084842970118497006 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [13, 4]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [9]⟩, ⟨.and, [16, 15]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
