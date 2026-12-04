import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139285 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18439988568897561127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [12]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [14, 7]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [15, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
