import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135233_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135233_aux

theorem PEqualNP.Outside.L_meta_135233 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3093103127240163520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135233_aux.witness (by decide +kernel)
