import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16884 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18172284119431520509 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [14, 5]⟩, ⟨.not, [15]⟩, ⟨.or, [13, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
