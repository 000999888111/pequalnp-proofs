import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16589 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3098204745131293384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [16, 14]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
