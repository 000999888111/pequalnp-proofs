import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [13, 0]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132077_aux

theorem PEqualNP.Outside.L_meta_132077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8568941377933606600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132077_aux.witness (by decide +kernel)
