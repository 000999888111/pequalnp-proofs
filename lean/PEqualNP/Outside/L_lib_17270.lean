import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17270 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204197766575088179 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [1, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [15, 9]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
