import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17143 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3531158571264637450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [13]⟩, ⟨.and, [16, 15]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
