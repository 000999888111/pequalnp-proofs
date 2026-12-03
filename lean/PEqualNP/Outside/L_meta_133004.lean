import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133004_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133004_aux

theorem PEqualNP.Outside.L_meta_133004 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3710121601440481104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133004_aux.witness (by decide +kernel)
