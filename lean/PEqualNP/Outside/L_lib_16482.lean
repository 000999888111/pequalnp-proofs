import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16482 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9481150198085385984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [15, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
