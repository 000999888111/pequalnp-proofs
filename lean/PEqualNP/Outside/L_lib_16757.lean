import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16757 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659534580558115744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [12, 2]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [16, 15]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
