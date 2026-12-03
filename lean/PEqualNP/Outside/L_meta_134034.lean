import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134034_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134034_aux

theorem PEqualNP.Outside.L_meta_134034 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4606900575309724320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134034_aux.witness (by decide +kernel)
