import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16550 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6869536875707596748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [12, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [15, 13]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
