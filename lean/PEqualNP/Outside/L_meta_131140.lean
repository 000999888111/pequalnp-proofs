import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131140_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 11]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131140_aux

theorem PEqualNP.Outside.L_meta_131140 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57525745338044496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_131140_aux.witness (by decide +kernel)
