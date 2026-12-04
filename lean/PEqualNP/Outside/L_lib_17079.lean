import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17079 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889101619368951892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [13, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [15, 9]⟩, ⟨.or, [16, 14]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
