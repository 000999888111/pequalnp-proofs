import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135322_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [9, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135322_aux

theorem PEqualNP.Outside.L_meta_135322 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757393049066816114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135322_aux.witness (by decide +kernel)
