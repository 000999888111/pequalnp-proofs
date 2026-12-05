import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143396

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_143396

theorem PEqualNP.Outside.L_meta_143396 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914690091192593 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
