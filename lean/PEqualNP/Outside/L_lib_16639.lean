import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16639 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207388637897964604 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [13]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [16, 9]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
