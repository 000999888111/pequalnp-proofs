import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139236 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151917024271396576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [13, 4]⟩, ⟨.not, [14]⟩, ⟨.and, [16, 15]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
