import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17202 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1233986283869354940 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [7]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 10]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 12]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
