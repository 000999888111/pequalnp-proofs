import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16677 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107024337324539648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [14, 5]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 10]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
