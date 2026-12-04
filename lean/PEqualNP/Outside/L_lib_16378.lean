import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16378 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15354413733505958128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [13]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [16, 14]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
