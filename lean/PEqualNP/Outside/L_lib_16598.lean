import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16598 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1139145500871503596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [8, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
