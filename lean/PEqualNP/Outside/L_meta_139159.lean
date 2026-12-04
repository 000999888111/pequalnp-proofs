import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139159 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12320435685127290892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [16, 13]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
