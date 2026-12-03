import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135226_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [4, 15]⟩,
    ⟨.or, [8, 16]⟩,
    ⟨.and, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135226_aux

theorem PEqualNP.Outside.L_meta_135226 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582020694143659936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135226_aux.witness (by decide +kernel)
