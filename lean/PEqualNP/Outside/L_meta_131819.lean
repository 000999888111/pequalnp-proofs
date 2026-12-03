import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131819_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131819_aux

theorem PEqualNP.Outside.L_meta_131819 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098701764444356420 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131819_aux.witness (by decide +kernel)
