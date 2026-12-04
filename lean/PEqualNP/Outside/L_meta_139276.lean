import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139276 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1008822072053599828 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 7]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
