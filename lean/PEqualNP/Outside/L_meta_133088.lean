import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133088_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133088_aux

theorem PEqualNP.Outside.L_meta_133088 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659231887912640596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133088_aux.witness (by decide +kernel)
