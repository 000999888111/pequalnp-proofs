import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135636_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135636_aux

theorem PEqualNP.Outside.L_meta_135636 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217241644342050577 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135636_aux.witness (by decide +kernel)
