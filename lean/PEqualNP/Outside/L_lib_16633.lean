import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16633 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151740113997815576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [3, 14]⟩, ⟨.not, [11]⟩, ⟨.and, [16, 15]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
