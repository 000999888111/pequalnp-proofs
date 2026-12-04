import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16543 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446672878199811630 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [12]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
