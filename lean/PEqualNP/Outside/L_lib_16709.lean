import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16709 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14792035006659122687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [12, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
