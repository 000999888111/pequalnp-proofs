import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134444_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [11]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [7, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134444_aux

theorem PEqualNP.Outside.L_meta_134444 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17564531952672165068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_134444_aux.witness (by decide +kernel)
