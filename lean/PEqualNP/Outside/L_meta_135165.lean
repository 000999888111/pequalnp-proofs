import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135165_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135165_aux

theorem PEqualNP.Outside.L_meta_135165 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5769668282733883392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135165_aux.witness (by decide +kernel)
