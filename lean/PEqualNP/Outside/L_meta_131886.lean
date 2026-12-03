import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131886_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [13, 0]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_131886_aux

theorem PEqualNP.Outside.L_meta_131886 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659528045049093439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131886_aux.witness (by decide +kernel)
