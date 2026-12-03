import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135522_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.or, [4, 15]⟩,
    ⟨.and, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135522_aux

theorem PEqualNP.Outside.L_meta_135522 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152761998379802720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135522_aux.witness (by decide +kernel)
