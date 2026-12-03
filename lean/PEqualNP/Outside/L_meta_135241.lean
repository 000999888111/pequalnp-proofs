import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135241_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135241_aux

theorem PEqualNP.Outside.L_meta_135241 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16520506358320333570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135241_aux.witness (by decide +kernel)
