import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16404 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14429745346609398000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [16, 12]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
