import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135059_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.or, [14, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_135059_aux

theorem PEqualNP.Outside.L_meta_135059 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1513444224822596992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135059_aux.witness (by decide +kernel)
