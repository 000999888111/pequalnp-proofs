import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134340_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [6, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134340_aux

theorem PEqualNP.Outside.L_meta_134340 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18280587737680958933 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_134340_aux.witness (by decide +kernel)
