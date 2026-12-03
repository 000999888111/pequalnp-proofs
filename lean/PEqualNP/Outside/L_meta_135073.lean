import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135073_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135073_aux

theorem PEqualNP.Outside.L_meta_135073 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374345643130343175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135073_aux.witness (by decide +kernel)
