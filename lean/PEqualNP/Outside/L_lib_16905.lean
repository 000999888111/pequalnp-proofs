import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16905 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2242538730860517880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [8, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [11, 15]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
