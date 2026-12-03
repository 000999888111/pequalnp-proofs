import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132093_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [14, 1]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132093_aux

theorem PEqualNP.Outside.L_meta_132093 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16197416821173517307 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132093_aux.witness (by decide +kernel)
