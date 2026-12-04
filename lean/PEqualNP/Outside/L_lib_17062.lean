import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17062 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9217320232512275520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [15, 11]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
