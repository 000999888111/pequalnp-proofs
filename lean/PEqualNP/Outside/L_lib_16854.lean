import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16854 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16703646302324327695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [11, 4]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 14]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
