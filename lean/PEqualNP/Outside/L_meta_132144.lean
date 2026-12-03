import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132144_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132144_aux

theorem PEqualNP.Outside.L_meta_132144 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18406471595270138980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_132144_aux.witness (by decide +kernel)
