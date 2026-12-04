import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16522 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15991965541576237040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [13, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 9]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
