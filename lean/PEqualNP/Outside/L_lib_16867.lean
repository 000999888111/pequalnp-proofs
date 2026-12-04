import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16867 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389318989258989823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 5]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
