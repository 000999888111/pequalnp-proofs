import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17324 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157257548388940595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 13]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
