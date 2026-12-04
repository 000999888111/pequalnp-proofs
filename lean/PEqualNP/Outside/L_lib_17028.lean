import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17028 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23644258876849396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [6, 12]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
