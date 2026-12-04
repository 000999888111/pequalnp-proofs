import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17325 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13489274918658739229 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [15, 13]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
