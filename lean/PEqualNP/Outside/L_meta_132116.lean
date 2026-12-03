import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132116_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [16, 7]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132116_aux

theorem PEqualNP.Outside.L_meta_132116 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870556060300671212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132116_aux.witness (by decide +kernel)
