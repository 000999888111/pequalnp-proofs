import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16672 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6076742296999357484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 10]⟩, ⟨.not, [8]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [16, 14]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
