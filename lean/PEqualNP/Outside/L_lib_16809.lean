import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16809 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151917088628863936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [16, 14]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
