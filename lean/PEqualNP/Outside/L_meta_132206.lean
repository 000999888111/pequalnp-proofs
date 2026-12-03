import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132206_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [15, 0]⟩,
    ⟨.and, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132206_aux

theorem PEqualNP.Outside.L_meta_132206 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12664017371064610978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132206_aux.witness (by decide +kernel)
