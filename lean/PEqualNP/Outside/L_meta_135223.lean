import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135223_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135223_aux

theorem PEqualNP.Outside.L_meta_135223 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15983799681163526143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135223_aux.witness (by decide +kernel)
