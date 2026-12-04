import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16364 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754848749373313027 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 10]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [14, 11]⟩, ⟨.not, [9]⟩, ⟨.or, [15, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
