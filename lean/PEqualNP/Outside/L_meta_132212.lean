import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132212_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.or, [13, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132212_aux

theorem PEqualNP.Outside.L_meta_132212 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12658509197017221674 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132212_aux.witness (by decide +kernel)
