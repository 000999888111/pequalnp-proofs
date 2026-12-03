import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132160_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132160_aux

theorem PEqualNP.Outside.L_meta_132160 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746769859371530836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132160_aux.witness (by decide +kernel)
