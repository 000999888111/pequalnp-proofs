import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139201 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16165073096951203077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [12, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
