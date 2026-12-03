import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135065_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135065_aux

theorem PEqualNP.Outside.L_meta_135065 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12924485752399372368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135065_aux.witness (by decide +kernel)
