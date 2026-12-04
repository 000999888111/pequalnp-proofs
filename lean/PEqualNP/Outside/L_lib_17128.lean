import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17128 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17941479777082618879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
