import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16992 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996729726869745166 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [15, 12]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
