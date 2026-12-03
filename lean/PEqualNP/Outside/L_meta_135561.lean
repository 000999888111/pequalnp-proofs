import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135561_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135561_aux

theorem PEqualNP.Outside.L_meta_135561 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422799716675807999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135561_aux.witness (by decide +kernel)
