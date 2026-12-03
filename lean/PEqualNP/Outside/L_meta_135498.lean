import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135498_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135498_aux

theorem PEqualNP.Outside.L_meta_135498 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6123899543256856112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135498_aux.witness (by decide +kernel)
