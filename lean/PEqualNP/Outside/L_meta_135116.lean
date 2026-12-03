import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135116_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135116_aux

theorem PEqualNP.Outside.L_meta_135116 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12586622666772621904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135116_aux.witness (by decide +kernel)
