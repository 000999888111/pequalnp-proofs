import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17248 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226335969925420895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [14, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [15, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
