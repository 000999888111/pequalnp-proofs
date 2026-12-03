import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135249_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135249_aux

theorem PEqualNP.Outside.L_meta_135249 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4555240902040252528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135249_aux.witness (by decide +kernel)
