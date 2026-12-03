import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135578_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135578_aux

theorem PEqualNP.Outside.L_meta_135578 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207380904809374991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135578_aux.witness (by decide +kernel)
