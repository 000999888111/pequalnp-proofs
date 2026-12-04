import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16842 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18228372753671205667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [9, 14]⟩, ⟨.not, [10]⟩, ⟨.or, [15, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
