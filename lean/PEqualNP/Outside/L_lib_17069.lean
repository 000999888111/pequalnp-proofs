import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17069 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14753942462603307695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 13]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
