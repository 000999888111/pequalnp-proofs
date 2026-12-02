import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131046_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [10]⟩,
    ⟨.or, [3, 5]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [8, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131046_aux

theorem PEqualNP.Outside.L_meta_131046 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149036786154500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_131046_aux.witness (by decide +kernel)
