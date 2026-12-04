import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16419 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442296498491236864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 1]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [14, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
