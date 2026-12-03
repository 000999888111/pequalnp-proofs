import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131883_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_131883_aux

theorem PEqualNP.Outside.L_meta_131883 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12442509721428827153 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131883_aux.witness (by decide +kernel)
