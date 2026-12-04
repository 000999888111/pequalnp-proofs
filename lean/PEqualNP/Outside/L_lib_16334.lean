import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16334 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14972797481599955114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [16, 11]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
