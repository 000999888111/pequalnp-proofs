import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17049 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375716739213142275 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.not, [4]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [6, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 11]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
