import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134055_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134055_aux

theorem PEqualNP.Outside.L_meta_134055 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835270239336788770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134055_aux.witness (by decide +kernel)
