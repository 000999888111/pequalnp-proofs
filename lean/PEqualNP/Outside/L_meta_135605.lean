import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135605_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 3]⟩,
    ⟨.and, [15, 6]⟩,
    ⟨.and, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_135605_aux

theorem PEqualNP.Outside.L_meta_135605 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392683495008411760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135605_aux.witness (by decide +kernel)
