import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17089 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2169094690760752368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [13, 2]⟩, ⟨.and, [14, 5]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 11]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
