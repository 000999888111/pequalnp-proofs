import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131176_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 10]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131176_aux

theorem PEqualNP.Outside.L_meta_131176 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974414886335107664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_131176_aux.witness (by decide +kernel)
