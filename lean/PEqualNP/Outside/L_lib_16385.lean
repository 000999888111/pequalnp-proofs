import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16385 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67818701934929348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [13, 8]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 12]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
