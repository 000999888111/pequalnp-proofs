import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135517_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135517_aux

theorem PEqualNP.Outside.L_meta_135517 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392419677987426392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135517_aux.witness (by decide +kernel)
