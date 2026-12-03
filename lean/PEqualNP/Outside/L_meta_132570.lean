import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132570_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [15, 13]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132570_aux

theorem PEqualNP.Outside.L_meta_132570 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8390894890837475842 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132570_aux.witness (by decide +kernel)
