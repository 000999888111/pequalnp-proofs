import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135332_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_135332_aux

theorem PEqualNP.Outside.L_meta_135332 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14955275152593374336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135332_aux.witness (by decide +kernel)
