import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16654 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17183203125738016575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [11, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [12, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
