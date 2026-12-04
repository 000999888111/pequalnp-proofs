import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139238 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9296574516887862220 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [7, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [16, 13]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
