import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16800 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18301791010653933567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 14]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
