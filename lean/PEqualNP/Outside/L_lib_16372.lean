import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16372 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16492433622784266239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [14, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [12, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
