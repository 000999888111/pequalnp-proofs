import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16488 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17014859031248678831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [2, 11]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
