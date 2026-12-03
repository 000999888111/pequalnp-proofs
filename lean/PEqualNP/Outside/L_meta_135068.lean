import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135068_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135068_aux

theorem PEqualNP.Outside.L_meta_135068 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17202344004993747385 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135068_aux.witness (by decide +kernel)
