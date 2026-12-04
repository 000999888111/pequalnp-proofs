import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16523 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2531883973482315712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [9]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [14, 6]⟩, ⟨.not, [12]⟩, ⟨.and, [15, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
