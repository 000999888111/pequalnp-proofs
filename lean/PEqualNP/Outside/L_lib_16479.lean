import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16479 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18421410251065904133 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 1]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [9, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
