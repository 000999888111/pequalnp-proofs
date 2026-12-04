import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16492 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6157265056502431936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [16, 8]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
