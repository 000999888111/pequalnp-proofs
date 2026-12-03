import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135320_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135320_aux

theorem PEqualNP.Outside.L_meta_135320 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17728146186700289911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_135320_aux.witness (by decide +kernel)
