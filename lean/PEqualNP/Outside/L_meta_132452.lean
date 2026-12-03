import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132452_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132452_aux

theorem PEqualNP.Outside.L_meta_132452 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465633199864086591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132452_aux.witness (by decide +kernel)
