import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17158 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17054266095859138560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 6]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 7]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
