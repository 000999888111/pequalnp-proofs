import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139188 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361432861690114389 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [9, 14]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
