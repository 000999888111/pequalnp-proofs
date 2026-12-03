import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132112_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132112_aux

theorem PEqualNP.Outside.L_meta_132112 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17212945383991257805 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132112_aux.witness (by decide +kernel)
