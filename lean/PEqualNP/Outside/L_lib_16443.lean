import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16443 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9652433651975341124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [1, 13]⟩, ⟨.not, [12]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 11]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
