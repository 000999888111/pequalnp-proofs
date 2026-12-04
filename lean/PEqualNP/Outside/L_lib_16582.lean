import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16582 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14906860384433449642 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [2, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [15, 4]⟩, ⟨.or, [16, 14]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
