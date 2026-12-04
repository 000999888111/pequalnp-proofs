import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139230 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17509697370467979605 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [11, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
